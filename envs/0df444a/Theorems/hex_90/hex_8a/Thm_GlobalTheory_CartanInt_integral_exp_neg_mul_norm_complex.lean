-- Prove2me | Theorems.hex_90.hex_8a.Thm_GlobalTheory_CartanInt_integral_exp_neg_mul_norm_complex
-- name    : GlobalTheory.CartanInt.integral_exp_neg_mul_norm_complex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:35:48.61434+00:00
-- url     : https://prove2.me/theorems/908a104f-2040-55cd-a9ed-c466f15fafa4
-- title:
--   Cartan Int: integral exp neg mul norm complex
-- statement:
--   The Cartan Int construction uses the integral exp neg mul norm complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralExpNegMulSumNorm.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralExpNegMulSumNorm.lean#L7-L16

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_dc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralExpNegMulSumNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
open GlobalTheory GlobalTheory.CartanInt

theorem GlobalTheory.CartanInt.integral_exp_neg_mul_norm_complex (b : ℝ) (hb : 0 < b) :
    ∫ z : ℂ, Real.exp (-(b * ‖z‖)) = 2 * Real.pi / b ^ 2 := by sorry
