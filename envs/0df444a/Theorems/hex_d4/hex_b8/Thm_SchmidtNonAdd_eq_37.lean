-- Prove2me | Theorems.hex_d4.hex_b8.Thm_SchmidtNonAdd_eq_37
-- name    : SchmidtNonAdd.eq_37
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:40.90497+00:00
-- url     : https://prove2.me/theorems/d4b83fef-2d2f-55e1-9470-c88ac3944057
-- title:
--   Main result, Eq. (37) (corrected: exact value when $1/\log_2(\alpha+1)$ is an integer) — bounds on $E_c^{(0,\infty)}(\hat\omega_\alpha)$
-- statement:
--   Let $0<\alpha\le\sqrt2-1$. The sequence $\frac1n\log_2 r_S(\hat\omega_\alpha^{\otimes n})$ (bipartition as in Eq. (36)) converges, and its limit $E=E_c^{(0,\infty)}(\hat\omega_\alpha)$ satisfies
--   $$\Big\lfloor\frac1{\log_2(\alpha+1)}\Big\rfloor^{-1}\ \ge\ E\ \ge\ \log_2(\alpha+1).$$
--   Moreover, whenever $1/\log_2(\alpha+1)$ is an integer (that is, $\alpha=2^{1/n}-1$ for an integer $n\ge2$), $E=\log_2(\alpha+1)$.
--
--   Differences from the source:
--   - generalization: 0 < α < √2 − 1 → 0 < α ≤ √2 − 1; reason: Theorem 2, from which (37) is derived, is stated with ≤; the source's open range is included
--   - correction: 'whenever log2(α+1) is an integer' the costs can all be computed → whenever 1/log₂(α+1) is an integer, E = log₂(α+1); reason: for α ∈ (0, √2−1], log₂(α+1) ∈ (0, 1/2] is never an integer, so the printed clause is empty; the two bounds of (37) meet exactly when ⌊1/log₂(α+1)⌋ = 1/log₂(α+1), i.e. α = 2^{1/n} − 1 as in Eq. (21)
--   - reading: E_c^(0,∞)(ω̂_α), Eq. (4) (with the operational form Eq. (5)) → regEntCost = lim_n (1/n) log₂ r_S(ω̂_α^{⊗n}) (limUnder), with convergence asserted; reason: the paper's own second expression in Eq. (4); its 'lim' presupposes existence
--   - encoding: ω̂_α^{⊗n} as a bipartite state (all A factors against all B factors) → published groupedPower (omegaHat α) n on (Fin n → Fin 2) × (Fin n → Fin 2); reason: the paper's regrouping A^n : B^n, made explicit
--   - encoding: minimum over pure-state ensembles {p_i, |ψ_i⟩} of max_i r(ψ_i) (Eqs. (2), (9)) → least k with ρ = Σ_a |v_a⟩⟨v_a| for a finite family of unnormalized vectors v_a, each of rank ≤ k (sInf over ℕ); reason: v_a = √p_a ψ_a; finite ensembles suffice (Carathéodory); the set is nonempty for every state, so the value is the same
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, Main result: Eq. (37) (p. 6), p. 6 (PDF p. 6)

import Mathlib
import Definitions.hex_97.hex_8d.Def_SchmidtNonAdd_Entanglement

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

/-- arXiv:1808.10516v1, Main result: Eq. (37) (p. 6): for `0 < α ≤ √2 − 1` the sequence
`(1/n) log₂ r_S(ω̂_α^{⊗n})` converges, its limit `E_c^(0,∞)(ω̂_α)` satisfies
`⌊1/log₂(α+1)⌋^{−1} ≥ E_c^(0,∞)(ω̂_α) ≥ log₂(α+1)`, and it equals `log₂(α+1)` whenever
`1/log₂(α+1)` is an integer. -/
theorem eq_37 (α : ℝ) (hα0 : 0 < α) (hα : α ≤ Real.sqrt 2 - 1) :
    Tendsto (entCostSeq (omegaHat α)) atTop (𝓝 (regEntCost (omegaHat α))) ∧
      1 / (⌊1 / Real.logb 2 (α + 1)⌋ : ℝ) ≥ regEntCost (omegaHat α) ∧
      regEntCost (omegaHat α) ≥ Real.logb 2 (α + 1) ∧
      ((∃ m : ℤ, 1 / Real.logb 2 (α + 1) = m) →
        regEntCost (omegaHat α) = Real.logb 2 (α + 1)) := by sorry

end SchmidtNonAdd
