-- Prove2me | Theorems.hex_72.hex_2f.Thm_Kyprianou_Ch06_Bridges_ResidualLifeRestoreV2
-- name    : Kyprianou.Ch06.Bridges.ResidualLifeRestoreV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T16:30:21.600062+00:00
-- url     : https://prove2.me/theorems/722f8df8-4ca0-5dd1-a22a-a7b0ff6a13ed
-- title:
--   Residual local-time lifetime restoration and ordering
-- statement:
--   If s<=l in NNReal then l-s<=l, the WithTop coercions satisfy ((l-s):WithTop NNReal)+(s:WithTop NNReal)=(l:WithTop NNReal), untopD recovers l-s, and coercions preserve s<=l, l/=top and residual ordering.
-- source:
--   Strict-tail regeneration helper for e7998f18: the tail residual lifetime is (life.untopD 0 - s). Under s<=l this gives tsub bounds, WithTop coercion add-restoration via tsub_add_cancel_of_le + WithTop.coe_add + untopD_coe, and coe monotonicity.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open Set MeasureTheory

theorem Kyprianou.Ch06.Bridges.ResidualLifeRestoreV2 (l s : NNReal) (h : s ≤ l) : (s ≤ l ∧ l - s ≤ l ∧ 0 ≤ l - s) ∧ ((((l - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal)) = (l : WithTop NNReal)) ∧ (WithTop.untopD 0 ((l - s : NNReal) : WithTop NNReal) = l - s) ∧ (((s : WithTop NNReal) ≤ (l : WithTop NNReal)) ∧ ((l : WithTop NNReal) ≠ ⊤) ∧ (((l - s : NNReal) : WithTop NNReal) ≤ (l : WithTop NNReal))) := by sorry
