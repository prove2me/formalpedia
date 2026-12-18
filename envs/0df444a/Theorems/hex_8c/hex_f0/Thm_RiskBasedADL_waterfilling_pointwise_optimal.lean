-- Prove2me | Theorems.hex_8c.hex_f0.Thm_RiskBasedADL_waterfilling_pointwise_optimal
-- name    : RiskBasedADL.waterfilling_pointwise_optimal
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:53.077708+00:00
-- url     : https://prove2.me/theorems/8cf05e7f-9c3d-5919-9ed6-2c4e2bcc1199
-- title:
--   Lemma A.7 — water-filling minimizes the realized loss at every price
-- statement:
--   Under Assumptions 2.1–2.2, let $x^\star=y(t^\star)$, where $t^\star\in(0,\max_i\ell_i(0))$ and $G(t^\star)=Q$. Then $L(x^\star,p)\le L(x,p)$ for every $x\in X$ and every $p\in\mathbb R$.
--
--   Differences from the source:
--   - encoding: maxᵢ over the accounts → ⨆ over Fin n; reason: Assumption 2.1 with Q > 0 forces n ≥ 1, so ⨆ is the maximum
--   - encoding: "x⋆ = y(t⋆) the water-filling allocation from Proposition A.6" → hypotheses t⋆ ∈ (0, maxᵢ ℓᵢ(0)), G(t⋆) = Q; reason: by Lemma A.5(iv) these hypotheses characterize the level of Proposition A.6
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Lemma A.7, p. 43

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset

namespace RiskBasedADL

/-- **Lemma A.7** (Pointwise optimality of water-filling; arXiv:2603.15963v2, Lemma A.7, p. 43). Let Assumptions
2.1–2.2 hold and let `x⋆ = y(t⋆)` be the water-filling allocation of Proposition A.6 (`t⋆` the
unique level of Lemma A.5 (iv)). Then `L(x⋆, p) ≤ L(x, p)` for all `x ∈ X` and `p ∈ ℝ`. -/
theorem waterfilling_pointwise_optimal {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    (tstar : ℝ) (ht : tstar ∈ Set.Ioo 0 M.maxLev0) (hG : M.G tstar = M.Q) :
    ∀ x ∈ M.feasible, ∀ p : ℝ, M.loss (M.yCap tstar) p ≤ M.loss x p := by sorry

end RiskBasedADL
