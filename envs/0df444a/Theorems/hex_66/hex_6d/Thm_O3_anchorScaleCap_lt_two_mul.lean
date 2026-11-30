-- Prove2me | Theorems.hex_66.hex_6d.Thm_O3_anchorScaleCap_lt_two_mul
-- name    : O3.anchorScaleCap_lt_two_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:20.603715+00:00
-- url     : https://prove2.me/theorems/666ddaf4-fc45-4ae9-b56b-30685f7771f0
-- title:
--   O3: anchor Scale Cap lt two mul
-- statement:
--   The O3 construction uses the anchor Scale Cap lt two mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Anchor.lean#L165-L179
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Anchor.lean#L165-L179

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor
set_option autoImplicit true
open O3

theorem O3.anchorScaleCap_lt_two_mul {M₀ L : ℝ}
    (hM₀ : 0 < M₀) (hM₀L : M₀ ≤ L) :
    anchorScale M₀ (anchorScaleCap M₀ L hM₀) < 2 * L := by sorry
