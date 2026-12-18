-- Prove2me | Theorems.hex_c1.hex_12.Thm_ChoresWMMS_corollary_1
-- name    : ChoresWMMS.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:17.950201+00:00
-- url     : https://prove2.me/theorems/c1129e3d-6eb8-5071-8e09-2a817180c5c9
-- title:
--   Corollary 1 — unequal weights admit costs with no WMMS allocation
-- statement:
--   For any two agents with weights $w_1>w_2>0$ there are nonnegative additive costs $(v_1,v_2)$ on some finite item set such that no allocation is WMMS (1-WMMS).
--
--   Differences from the source:
--   - generalization: 'given any two agents with w_1 > w_2' (model weights normalized, 0 < w_i < 1, w_1 + w_2 = 1) → any reals w_1 > w_2 > 0 (not necessarily normalized); items Fin m; reason: WMMS is invariant under scaling the weights (p. 5), so the normalized pairs are the special case
-- source:
--   arXiv:2510.06581v2, Corollary 1, p. 19

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

/-- Corollary 1 (arXiv:2510.06581v2, p. 19): for any two agents with weights `w_1 > w_2 > 0` there
are nonnegative additive costs `(v_1, v_2)` (on some finite item set) such that no allocation is
WMMS (1-WMMS). -/
theorem corollary_1 (w₁ w₂ : ℝ) (hw₂ : 0 < w₂) (hw : w₂ < w₁) :
    ∃ (m : ℕ) (v : Fin 2 → Fin m → ℝ), (∀ i e, 0 ≤ v i e) ∧
      ∀ A : Fin m → Fin 2,
        ¬ IsApproxWMMS (⟨![w₁, w₂], v⟩ : Instance (Fin 2) (Fin m)) 1 A := by sorry

end ChoresWMMS
