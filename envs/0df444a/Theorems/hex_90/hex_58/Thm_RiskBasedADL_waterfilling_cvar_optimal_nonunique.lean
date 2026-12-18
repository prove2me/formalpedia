-- Prove2me | Theorems.hex_90.hex_58.Thm_RiskBasedADL_waterfilling_cvar_optimal_nonunique
-- name    : RiskBasedADL.waterfilling_cvar_optimal_nonunique
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:12.021332+00:00
-- url     : https://prove2.me/theorems/90584480-8edc-5d5d-8e97-c7145f31884d
-- title:
--   Theorem 2.16 — water-filling is CVaR-optimal for every $\beta$; the optimizer may be a continuum
-- statement:
--   1. Let Assumptions 2.1–2.3 hold, let $t^\star$ be the root of (8), and let $x^{WF}=y(t^\star)$ be the water-filling allocation of Theorem 2.4. Then $x^{WF}$ solves the CVaR-ADL problem (9) for every $\beta\in(0,1)$.
--   2. The solution may be non-unique. Some instance satisfying Assumptions 2.1–2.3 and some $\beta\in(0,1)$ have an optimizer set of (9) that contains a nondegenerate segment $\{x+\theta(y-x):\theta\in[0,1]\}$ with $x\ne y$, hence a continuum. Example A.19 is such an instance.
--
--   Differences from the source:
--   - reading: "in general, (9) may admit a continuum of optimizers" → there exist an instance satisfying Assumptions 2.1–2.3 and β ∈ (0, 1) whose optimizer set contains a nondegenerate segment; reason: Example A.19 (p. 58) witnesses this; a segment is a continuum
--   - encoding: an instance on some probability space → an instance with sample space ℝ, a probability measure P′ and price p_T′ : ℝ → ℝ; reason: the assumptions and CVaR depend only on the law of p_T, so any instance can be moved to (ℝ, law of p_T, id)
--   - encoding: "x^WF the (unique) water-filling allocation" → y(t⋆) for t⋆ with G(t⋆) = Q; reason: by Theorem 2.4 the root of (8) is unique
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Theorem 2.16, p. 16

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
import Definitions.hex_16.hex_40.Def_RiskBasedADL_CVaR

open MeasureTheory

namespace RiskBasedADL

/-- **Theorem 2.16** (arXiv:2603.15963v2, Theorem 2.16, p. 16). Let `x^WF = y(t⋆)` be the (unique) water-filling
allocation of Theorem 2.4 (`t⋆` the root of (8)). Then `x^WF` is an optimizer of the CVaR-ADL
problem (9) for every `β ∈ (0, 1)`. However, the solution may be non-unique: there is an instance
(satisfying Assumptions 2.1–2.3) and a level `β ∈ (0, 1)` for which (9) admits a continuum of
optimizers, namely a nondegenerate segment `{x + θ (y − x) : θ ∈ [0, 1]}`, `x ≠ y`.

**Formalization Note** The first clause is for the given instance (any model satisfying
Assumptions 2.1–2.3, any probability space). In the existential clause the probability space is
`ℝ` with a probability measure `P` and price `p_T : ℝ → ℝ` (Example A.19, p. 58, has this form:
`P` the law of `1 + Exp(1)`, `p_T = id`). -/
theorem waterfilling_cvar_optimal_nonunique {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) (tstar : ℝ) (hG : M.G tstar = M.Q) :
    (∀ β ∈ Set.Ioo (0 : ℝ) 1, M.SolvesCVaR P pT β (M.yCap tstar)) ∧
    ∃ (m : ℕ) (M' : SingleAssetModel m) (P' : Measure ℝ) (pT' : ℝ → ℝ) (β : ℝ),
      IsProbabilityMeasure P' ∧ M'.Assumption21 ∧ M'.Assumption22 ∧ Assumption23 P' M'.pτ pT' ∧
      β ∈ Set.Ioo 0 1 ∧
      ∃ x y : Fin m → ℝ, x ≠ y ∧
        ∀ θ ∈ Set.Icc (0 : ℝ) 1, M'.SolvesCVaR P' pT' β (x + θ • (y - x)) := by sorry

end RiskBasedADL
