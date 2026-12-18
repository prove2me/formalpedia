-- Prove2me | Theorems.hex_a0.hex_f2.Thm_HamSimOptLB_theorem_2
-- name    : HamSimOptLB.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:49.69232+00:00
-- url     : https://prove2.me/theorems/a0f29c49-b916-5ea4-aa2b-77b88787ffa6
-- title:
--   Theorem 2 — classical-query lower bound $Q\ge\Omega\big(\min_{0\le K\le L}(Kt+t^2\lambda_K^2/\epsilon)\big)$
-- statement:
--   There are absolute constants $c>0$ and $\epsilon_0>0$ such that the following holds. Let $a_1\ge\dots\ge a_L>0$ with $\sum_ja_j=1$ (Eq. (1)), $t\ge1$ and $\epsilon\in(0,\epsilon_0)$. Then there is a probability distribution $\mu$ over finitely many time-dependent Hamiltonians $H_s(\tau)=\sum_ja_jh_{s,j}(\tau)$ on some number $n$ of qubits (each piecewise constant on finitely many intervals of $(0,t]$, with Hermitian, $2$-local, pairwise distinct terms of operator norm $1$), with classical oracles $O_{H_s}(j,\tau)=(a_j,h_{s,j}(\tau))$ for $(j,\tau)\in[L]\times(0,t]$, such that every randomized adaptive algorithm making at most $Q$ classical queries to $O_{H_s}$ whose output channel $\mathcal E_{H_s}$ satisfies
--   $$\mathbb E_{s\sim\mu}\Big[\tfrac12\|\mathcal E_{H_s}(\rho)-\mathcal U_{H_s}(\rho)\|_1\Big]\le\epsilon\tag{14}$$
--   for all density matrices $\rho$ must satisfy
--   $$Q\ge c\min_{0\le K\le L}\Big(Kt+\frac{t^2\lambda_K^2}{\epsilon}\Big).\tag{15}$$
--
--   Differences from the source:
--   - reading: Q ≥ Ω(min_{0≤K≤L}(Kt + t²λ_K²/ϵ)) for t, a, ϵ 'as defined in Theorem 1' (sufficiently small ϵ) → ∃ c > 0, ∃ ϵ₀ > 0 (absolute, quantified before L, a, t, ϵ and the algorithm) with c · splitCost a t ϵ ≤ Q for all ϵ ∈ (0, ϵ₀); reason: as for Theorem 1: Lemmas 8-9 give cost + C ≥ c·min, the min is ≥ 1 for t ≥ 1, and with no query the head bound (D26) and Σ a_j = 1 force ϵ above an absolute constant, so the multiplicative form follows
--   - reading: 'Given t' with the convention t ≥ 1 (p. 2); the hard instances of Definitions B.3-B.4 use a positive integer t → every real t with 1 ≤ t; reason: the paper's standing convention is t ≥ 1 real; a non-integer t uses ⌈t⌉ blocks of duration t/⌈t⌉ (block coefficients (t/⌈t⌉)a_j ≤ 1 ≤ π/2), and the comparison (B10)-(B15) goes through with factor 1/4; for t < 1 the multiplicative form fails (t ≤ ϵ lets the identity channel succeed)
--   - reading: E_H[½‖E_H(ρ) − U_H(ρ)‖₁] ≤ ϵ (14) → Σ_s μ s · traceDist (alg.output (O_{H_s}) ρ) (U_{H_s} ρ U_{H_s}†) ≤ ϵ: expectation over the hard distribution, the algorithm's internal randomness averaged inside the norm; reason: the proofs use E_s = E_{r|s}[E_r] ((D17), (D23)); this hypothesis is weaker than averaging the norm over the internal randomness too, so the reading is the stronger theorem
--   - reading: 'must make Q queries … for Q satisfying' / 'making Q classical queries' → Q bounds the number of queries on every run (MakesAtMost Q); reason: Definition B.5: 'After at most Q oracle calls'; the bound is on the query depth, not an expectation
--   - generalization: there is a distribution over Hamiltonians H(τ) (of the form of Theorem 1) with classical oracles O_H → a finitely supported distribution μ : Fin N → ℝ over H : Fin N → PWHamiltonian (Fin n) L, every one admissible (piecewise constant on a finite partition, Hermitian 2-local pairwise distinct terms of norm 1); reason: a stronger existential: the paper's witness (Definition B.4 with ⌈t⌉ blocks, signs from (D2)) is finitely supported and has all these properties
--   - encoding: classical oracle O_H: input (j, τ) ∈ [L] × (0, t], returns a classical description of a_j and h_j(τ) → queries Fin L × Set.Ioc 0 t, answers (a j, h τ j) : ℝ × Op (Fin n) (PWHamiltonian.oracle); reason: the description is the pair itself; the algorithm may branch on it arbitrarily
--   - encoding: an algorithm with classical oracle access, randomized and adaptive, outputting a channel after at most Q calls (Definition B.5) → QueryAlgorithm: a finitely supported distribution over decision trees with Kraus-channel leaves; MakesAtMost Q bounds every root-to-leaf path; output = Σ_r p_r (leaf channel reached); reason: the paper's internal randomness is a finite mixture as in Appendix C; infinite mixtures are approximated by finite ones within any δ and the bound is continuous in ϵ; every CPTP map has a finite Kraus form
--   - encoding: a_1 ≥ a_2 ≥ … ≥ a_L > 0, Σ_j a_j = 1 (Eq. (1)) → IsCoeffVec a: Antitone a, ∀ i, 0 < a i, Σ a = 1; reason: Lean convention; same vectors (L ≥ 1 is forced by Σ a = 1)
--   - encoding: ideal time evolution T exp(−i∫_0^t H(τ)dτ) → PWHamiltonian.evolution: ordered product e^{−i(τ_m−τ_{m−1})H(τ_m)} ⋯ e^{−i(τ_1−τ_0)H(τ_1)}; reason: for a piecewise-constant H the time-ordered exponential is this ordered product, the first piece acting first
--   - encoding: ½‖X − Y‖₁ for all density matrices ρ of the system → SparseHamSim.traceDist (½ · sum of singular values) for all ρ with IsDensity ρ (PSD, trace 1); reason: Lean convention; same quantity
--   - encoding: 1-based coefficients a_1, …, a_L and λ_K = Σ_{j>K} a_j → a : Fin L → ℝ (0-based, a_j = a ⟨j−1, _⟩), tailMass a K = Σ over 0-based i ≥ K; reason: Lean convention; same values
--   - encoding: min over 0 ≤ K ≤ L → splitCost: Finset.inf' over the nonempty Finset.range (L + 1); reason: the minimum of finitely many reals; K = 0 and K = L included
-- source:
--   A. Zlokapa, R. R. Allen, A. W. Harrow, Optimal Lower Bounds for Hamiltonian Simulation, arXiv:2607.19852v1, Theorem 2, p. 3

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_21.hex_d7.Def_HamSimOptLB_QueryModel
import Definitions.hex_42.hex_14.Def_HamSimOptLB_TimeEvolution

namespace HamSimOptLB

open SparseHamSim

/-- **Theorem 2** (Query lower bound; arXiv:2607.19852v1, Theorem 2, p. 3). There are absolute
constants `c > 0` and `ϵ₀ > 0` such that for every coefficient vector `a_1 ≥ ⋯ ≥ a_L > 0`,
`∑_j a_j = 1` (Eq. (1)), every `t ≥ 1` and every `ϵ ∈ (0, ϵ₀)` there is a probability distribution
`μ` over finitely many time-dependent Hamiltonians `H_s(τ) = ∑_j a_j h_{s,j}(τ)` on `n` qubits (each
piecewise constant on `(0, t]`, with Hermitian, 2-local, pairwise distinct terms of operator norm
`1`), with classical oracles `O_{H_s}(j, τ) = (a_j, h_{s,j}(τ))`, such that every randomized
adaptive algorithm making at most `Q` classical queries to `O_{H_s}`, whose output channel `E_s`
(averaged over its internal randomness) satisfies `E_{s∼μ}[½‖E_s(ρ) − U_{H_s}(ρ)‖₁] ≤ ϵ` for all
density matrices `ρ` (Eq. (14)), has `Q ≥ c · min_{0≤K≤L}(Kt + t²λ_K²/ϵ)` (Eq. (15)). -/
theorem theorem_2 :
    ∃ c > (0 : ℝ), ∃ ϵ₀ > (0 : ℝ), ∀ (L : ℕ) (a : Fin L → ℝ), IsCoeffVec a →
      ∀ t : ℝ, 1 ≤ t → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ →
      ∃ (n N : ℕ) (μ : Fin N → ℝ) (H : Fin N → PWHamiltonian (Fin n) L),
        (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 ∧ (∀ s, (H s).IsAdmissible t) ∧
        ∀ (Q : ℕ) (alg : QueryAlgorithm (Fin L × Set.Ioc (0 : ℝ) t) (ℝ × Op (Fin n)) (Fin n)),
          alg.MakesAtMost Q →
          (∀ ρ : Op (Fin n), IsDensity ρ →
            ∑ s, μ s * traceDist (alg.output ((H s).oracle a t) ρ)
              (conjBy ((H s).evolution a) ρ) ≤ ϵ) →
          c * splitCost a t ϵ ≤ (Q : ℝ) := by sorry

end HamSimOptLB
