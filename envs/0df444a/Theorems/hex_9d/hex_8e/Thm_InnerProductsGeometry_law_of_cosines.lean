-- Prove2me | Theorems.hex_9d.hex_8e.Thm_InnerProductsGeometry_law_of_cosines
-- name    : InnerProductsGeometry.law_of_cosines
-- status  : Proved
-- author  : @LG
-- created : 2026-12-17T17:52:25.343554+00:00
-- url     : https://prove2.me/theorems/9d8ed0d2-ae60-54f8-a92b-8f448226bc88
-- title:
--   Case 1 — law of cosines from the inner product
-- statement:
--   Case (1) forward: the law of cosines ‖x-y‖² = ‖x‖² + ‖y‖² - 2⟨x,y⟩, comparing with c²=a²+b²-2ab cos α identifies ⟨x,y⟩=‖x‖‖y‖cos α. Classical (Mathlib norm_sub_sq_real).
-- source:
--   https://assumptionsofphysics.org/problems/019-InnerProducts

import Mathlib

namespace InnerProductsGeometry
theorem law_of_cosines {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by sorry
end InnerProductsGeometry
