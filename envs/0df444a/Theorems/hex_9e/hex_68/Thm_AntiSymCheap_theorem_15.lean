-- Prove2me | Theorems.hex_9e.hex_68.Thm_AntiSymCheap_theorem_15
-- name    : AntiSymCheap.theorem_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:27.155036+00:00
-- url     : https://prove2.me/theorems/9e68dd2d-8445-5cbd-bc54-0620f6015397
-- title:
--   Theorem 15: unitary Schur sampling by repeated anti-symmetrization, with gate counts (corrected: input $\rho^{\otimes n}$ with $\rho$ on $\mathbb C^d$)
-- statement:
--   Let $d,n\ge1$, $W$ admissible and $\delta\in(0,1]$.
--   1. For every state $\rho$ on $\mathbb C^d$, Algorithm 5 on $\rho^{\otimes n}$ returns $\sigma$ (the sampled register, jointly with the label $\lambda$) such that $\|\sigma-\sum_{\lambda\vdash n}\rho[\lambda]\otimes|\lambda\rangle\langle\lambda|\|_1\le\delta$ (Eq. (79)). Here $U_{\rm schur}\rho[\lambda]U_{\rm schur}^\dagger=|0_\lambda\rangle\langle0_\lambda|\otimes\operatorname{Tr}_{V_\lambda}[U_{\rm schur}\Pi_\lambda\rho^{\otimes n}\Pi_\lambda U_{\rm schur}^\dagger]$ (Eq. (80)), and $\|\cdot\|_1$ is the trace norm.
--   2. Every run uses at most $2n\lceil nd\log(2nd/\delta)\rceil$ controlled-SWAP operations.
--   3. T-count $O(n^2d\log(d)\log^2(nd/\delta))$: an absolute $C$ and, for all $d,n,\delta$, a Clifford+T implementation with the same accuracy and at most $C\,n^2d\log(d)\log^2(nd/\delta)$ T gates on every branch.
--
--   Differences from the source:
--   - correction: Algorithm 5 input line: "A state ρ^{⊗n} for unknown ρ ∈ L((ℂ^d)^{⊗n})" → ρ a density matrix on ℂ^d and input ρ^{⊗n} on (ℂ^d)^{⊗n}; reason: typo: ρ^{⊗n} is an n-qudit state only for ρ ∈ L(ℂ^d); Eq. (80), Algorithm 6's input line and the proof's Eqs. (89)-(90) use ρ ∈ L(ℂ^d), and the W_λ-preservation argument of the proof fails for a general n-qudit input
--   - encoding: registers as sets of qudits that move between registers → a classical-quantum state on the fixed n-qudit space indexed by the content S of the anti-symmetric register; the outcome-k output is the reduced state of the register qudits in increasing order; reason: the algorithms only relabel qudits; the returned state is anti-symmetric, so P_σ X P_σ† = X and the order of the register does not change it
--   - reading: Algorithm 1 step 1: "Let W be any unitary preparing the uniform superposition" → the algorithms take a family W of such unitaries (IsPrepFamily W) and the statement holds for every such family; reason: the paper leaves W free; the guarantee is claimed for every choice
--   - reading: d, n (not quantified) → d ≥ 1, n ≥ 1; reason: standing assumption: qudits ℂ^d with d ≥ 1, and at least one input qudit
--   - reading: "an accuracy parameter δ" → δ ∈ (0, 1]; reason: the paper gives no range; for δ ≥ 2nd the round count log(2nd/δ) is not positive
--   - reading: log in ⌈nd log(d/ϵ)⌉ and 2n⌈nd log(2nd/δ)⌉ (base not stated) → natural logarithm; reason: the paper fixes no base; the bound changes with the base, so one base is fixed
--   - encoding: Algorithm 3 called "with parameter ϵ = δ/2n" on the unsampled register → Algorithm 3 with ϵ = δ/(2n) and its own number of qudits |U| as its n: ⌈|U| d log(2nd/δ)⌉ repetitions; reason: Algorithm 3's n is the size of its input; Eq. (77) bounds it by the original n
--   - encoding: Σ over all λ ⊢ n → Σ over λ ⊢_d n (at most d rows, the published Partition d n); reason: for more than d rows Π_λ = 0, ρ[λ] = 0 and the algorithm never returns a column longer than d, so those terms vanish
--   - reading: "It requires at most 2n⌈nd log(2nd/δ)⌉ controlled-SWAP operations" → schurCswapCount d n δ ≤ 2n⌈nd log(2nd/δ)⌉: the worst case over all runs (all random choices and outcomes), counting each controlled −P_{(i,k+1)} of U_A in step 2 and again in the correction of step 6 of Algorithm 1; reason: the count of Eq. (77): at most 2k per call of Algorithm 1
--   - reading: "has T-count O(n²d log(d) log²(nd/δ))" → ∃ absolute C > 0 such that for all d, n ≥ 1 and δ ∈ (0, 1] some adaptive Clifford+T circuit (qudits in ⌈log₂ d⌉ qubits, ancillas |0⟩, final ancilla measurement decoded classically) meets the same accuracy guarantee with the same δ and has at most C n² d log(d) log²(nd/δ) T gates on every branch; weight leaving the code space counts as error; reason: the O(·) bound read with every parameter quantified; the paper's rotation-synthesis error (Eq. (78)) is absorbed into the constant
--   - encoding: ρ[λ] of Eq. (80) via a fixed U_schur and |0_λ⟩ → ρ[λ] = dim V_λ · Π_A Π_λ ρ^{⊗n} Π_λ Π_A with Π_A = Π^{λ′_1}_anti ⊗ ⋯ ⊗ Π^{λ′_{λ_1}}_anti; reason: Eq. (101) and Lemma 21 give U_schur Π_A Π_λ U_schur† = |0_λ⟩⟨0_λ| ⊗ I_{W_λ}; Π_λ ρ^{⊗n} Π_λ = U†(I_{V_λ} ⊗ ω)U and Tr_{V_λ} gives dim V_λ · ω; the paper notes ρ[λ] does not depend on U_schur
--   - encoding: ‖σ − Σ_λ ρ[λ] ⊗ |λ⟩⟨λ|‖₁ for the classical-quantum σ → Σ_{λ ⊢_d n} ‖σ_λ − ρ[λ]‖₁ + Σ_{labels that are not partitions} Tr σ_L; reason: the trace norm of a block-diagonal operator is the sum of the block norms, and the blocks σ_L are positive semidefinite
--   - encoding: the sampled register (blocks appended in production order) → the n qudits reordered block after block, each block in increasing qudit order; reason: each block is anti-symmetric, so its internal order does not change the state
-- source:
--   arXiv:2610.06737v1, Theorem 15, p. 23

import Mathlib
import Definitions.hex_2d.hex_97.Def_AntiSymCheap_CliffordT

/-!
# Theorem 15

arXiv:2610.06737v1, Theorem 15, p. 23 (Algorithm 5, pp. 22-23).
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Theorem 15 (p. 23): Algorithm 5 is correct — for every `d, n ≥ 1`, every admissible `W`,
every `δ ∈ (0, 1]` and every state `ρ` on `ℂ^d`, on input `ρ^{⊗n}` it returns `σ` with
`‖σ − Σ_{λ ⊢ n} ρ[λ] ⊗ |λ⟩⟨λ|‖₁ ≤ δ` (Eq. (79); the cq trace norm is the sum over labels of the
block trace norms, and blocks whose label is not a partition contribute their trace); every run
uses at most `2n⌈nd log(2nd/δ)⌉` controlled-SWAP operations; and it has T-count
`O(n² d log(d) log²(nd/δ))` (an absolute `C` and, for all `d, n ≥ 1`, `δ ∈ (0, 1]`, a
Clifford+T implementation with the same accuracy and at most `C n² d log(d) log²(nd/δ)` T gates
on every branch). -/
theorem theorem_15 :
    (∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ W : PrepFamily, IsPrepFamily W → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ →
        (∑ μ : Partition d n,
            traceNorm (alg5Out d W δ ρ (colList μ.val) - rhoBracket ρ μ)) +
          alg5Stray (n := n) d W δ ρ ≤ δ) ∧
    (∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (schurCswapCount d n δ : ℝ) ≤ 2 * n * ⌈(n : ℝ) * d * Real.log (2 * n * d / δ)⌉₊) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ (a : ℕ) (A : ConstOverheadCompile.Main.AdaptiveCircuit
          ConstOverheadCompile.Main.Supplement.CliffordTS (n * qubitsPerQudit d + a))
        (lab : Qubits a → List ℕ),
        IsCliffordTUnitarySchur d n δ A lab ∧ (tCount A : ℝ) ≤ tBound C d n δ) := by sorry

end AntiSymCheap
