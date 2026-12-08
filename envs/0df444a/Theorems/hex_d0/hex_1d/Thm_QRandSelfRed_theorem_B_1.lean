-- Prove2me | Theorems.hex_d0.hex_1d.Thm_QRandSelfRed_theorem_B_1
-- name    : QRandSelfRed.theorem_B_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:14.222076+00:00
-- url     : https://prove2.me/theorems/d01db252-5839-5733-ad38-5a3bb522a46b
-- title:
--   Theorem B.1 — Theorem 4.1 and Corollary 4.2 for unitary average-case oracles with E_z[p_z] ≥ ε, with access to U_𝒪 and U_𝒪†
-- statement:
--   There is one family of randomized quantum oracle algorithms, one for each $n$, $0<\varepsilon\le1/2$, $b,\kappa\in[n]$, workspace size $w$ and finite field $\mathbb F$ (fixed before $c$, $T$, $M$ and the oracle; it may apply the oracle and its inverse, each use costing $T$ and counted as a $U_{\mathcal O}$-query) such that: for every $M$ and every unitary $U_{\mathcal O}$ on $\mathbb F^n\otimes\mathbb F^n\otimes(\mathbb C^2)^{\otimes w}$ with clean action $U_{\mathcal O}|z,0,0\rangle=|z\rangle\sum_y\alpha_{z,y}|y\rangle|\gamma_{z,y}\rangle$ and $\mathbb E_{z\sim\mathbb F^n}[p_z]\ge\varepsilon$, $p_z=\|(I\otimes|Mz\rangle\langle Mz|\otimes I)U_{\mathcal O}|z,0,0\rangle\|^2$ (Eq. (3)), and every $x$, $\Pr[\mathcal R(x)=Mx]\ge2/3$ (including the oracle's internal randomness and measurements); there is one universal $C_1>0$ such that every run satisfies, for every $T\ge n$, all bounds of Theorem 4.1 (both time forms); and for every $c\ge1$ there is $C>0$ such that every run satisfies, for every $T\ge n$, all four clauses of Corollary 4.2 with this $c$.
--
--   Differences from the source:
--   - reading: an oracle satisfying Eq. (3), "accessible together with its inverse" → any unitary V on 𝔽^n ⊗ 𝔽^n ⊗ (ℂ²)^{⊗w} with the clean-action form (CleanForm), queried through a gate for V and V†; the workspace size w is a public parameter; reason: Appendix B, pp. 35-36: a coherent implementation with deferred measurements, input register kept
--   - reading: "the conclusions of Theorem 4.1 … This includes the optimized bounds in Corollary 4.2" → success ≥ 2/3 and Thm41Bounds and Cor42Bounds on every run, with U_𝒪-queries counting uses of V and V†; reason: the theorem transfers every clause of both results
--   - reading: every O(·), Õ(·) and the exponent O(log(1/ε)) → one universal constant C > 0 chosen before every parameter: Õ(f) ≤ C·f·(log₂(2 + X))^C with X the sum of the parameters whose logarithms are hidden, and (q/ε)^{O(log 1/ε)} ≤ (q/ε)^{C·log₂(1/ε)}; reason: Section 3 (p. 12): Õ hides polylogarithmic factors in n, q, 1/ε and the inverse error parameters; universal constants are the paper's convention
--   - reading: standard uniform quantum oracle circuit model with U_M, U_𝒪 (Section 3.4) → circuits of arbitrary one- and two-qubit unitaries and query gates on bit registers (field and index encodings chosen by the algorithm, identity on non-code strings), measurements deferred to the end, classical randomness as a uniform seed over finitely many circuits; time = elementary gates + U_M queries + T per U_𝒪 query; reason: the paper's model up to constant factors (deferred measurement); the field is a public parameter and a standard representation of it is part of the algorithm
--   - reading: a randomized *uniform* algorithm (a deterministic classical compiler outputs the circuit for each seed) → a family of randomized circuits for each choice of the public parameters (n, 𝔽, ε, b, κ, input x), chosen before M and 𝒪; computability of the compiler is not formalized; reason: the success and resource claims concern the circuits; quantifying them before the oracles keeps the oracle-independence the statement needs
--   - reading: resource bounds of the algorithm → bounds on every seed (worst case over the internal randomness); reason: the paper's algorithm has fixed worst-case bounds; this is at least as strong as an expected bound
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Theorem B.1, p. 36

import Definitions.hex_9a.hex_e4.Def_QRandSelfRed_Oracle

namespace QRandSelfRed

open Matrix

/-- **Theorem B.1** (arXiv:2609.39823v1, Theorem B.1, p. 36). "The conclusions of Theorem 4.1
also hold for an oracle satisfying Eq. (3). This includes the optimized bounds in Corollary 4.2.
Here `T ≥ n` is the cost of one use of the original oracle or its inverse, and the success
probability includes the oracle's internal randomness and quantum measurements."

The oracle is any unitary `V` on `𝔽^n ⊗ 𝔽^n ⊗ (ℂ²)^{⊗w}` (input, output, workspace) with the
clean action `V|z,0,0⟩ = |z⟩ Σ_y α_{z,y}|y⟩|γ_{z,y}⟩` (`CleanForm`) and Eq. (3):
`E_z[p_z] ≥ ε`, `p_z = ‖(I ⊗ |Mz⟩⟨Mz| ⊗ I) V|z,0,0⟩‖²`. The algorithm may apply `V` and `V†`
(each use costs `T` and is counted as a `U_𝒪`-query). There is one family of algorithms,
indexed by the public parameters `n, ε, b, κ`, the workspace size `w` and the field, chosen
before `c`, `T`, `M` and `V`, with success `≥ 2/3` on every `x`, for every `M` and every such
`V`; one universal constant `C₁` such that every run satisfies, for every `T ≥ n`, the bounds
of Theorem 4.1 (`Thm41Bounds`); and, for every `c ≥ 1`, a constant `C` such that every run
satisfies, for every `T ≥ n`, the four clauses of Corollary 4.2 (`Cor42Bounds`). -/
theorem theorem_B_1 :
    ∃ Alg : ∀ (n : ℕ) (_ε : ℝ) (_b _κ w : ℕ) (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽],
        LinAlgB 𝔽 n w,
      (∀ (n : ℕ) (ε : ℝ) (b κ w : ℕ), 0 < ε → ε ≤ 1 / 2 → 1 ≤ b → b ≤ n → 1 ≤ κ → κ ≤ n →
        ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
          (M : Matrix (Fin n) (Fin n) 𝔽) (V : Matrix (OBasis 𝔽 n w) (OBasis 𝔽 n w) ℂ),
          V ∈ Matrix.unitaryGroup (OBasis 𝔽 n w) ℂ → CleanForm V → avgCorrect M V ≥ ε →
            ∀ x : Fin n → 𝔽, (Alg n ε b κ w 𝔽).successProb M V x ≥ 2 / 3) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧
        ∀ (n : ℕ) (ε : ℝ) (b κ w : ℕ), 0 < ε → ε ≤ 1 / 2 → 1 ≤ b → b ≤ n → 1 ≤ κ → κ ≤ n →
          ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
            (x : Fin n → 𝔽) (σ : Fin (((Alg n ε b κ w 𝔽).alg x).S + 1)) (T : ℕ), n ≤ T →
            Thm41Bounds C₁ n (Fintype.card 𝔽) b κ T ε (((Alg n ε b κ w 𝔽).alg x).circ σ).nO
              (((Alg n ε b κ w 𝔽).alg x).circ σ).nM
              ((((Alg n ε b κ w 𝔽).alg x).circ σ).time T)) ∧
      ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (ε : ℝ) (b κ w : ℕ), 0 < ε → ε ≤ 1 / 2 → 1 ≤ b → b ≤ n → 1 ≤ κ → κ ≤ n →
          ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
            (x : Fin n → 𝔽) (σ : Fin (((Alg n ε b κ w 𝔽).alg x).S + 1)) (T : ℕ), n ≤ T →
            Cor42Bounds c C n (Fintype.card 𝔽) b κ T ε (((Alg n ε b κ w 𝔽).alg x).circ σ).nO
              (((Alg n ε b κ w 𝔽).alg x).circ σ).nM
              ((((Alg n ε b κ w 𝔽).alg x).circ σ).time T) := by sorry

end QRandSelfRed
