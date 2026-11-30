-- Prove2me | Theorems.hex_d0.hex_f4.Thm_GlobalTheory_PDA_stdPoly_two
-- name    : GlobalTheory.PDA.stdPoly_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:47.403587+00:00
-- url     : https://prove2.me/theorems/d0f4048c-e648-546a-9beb-bb4463ecfed0
-- title:
--   PDA: std Poly two
-- statement:
--   The PDA construction uses the std Poly two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L346-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RatBasisLinearIndependentInt.lean#L346-L349

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
open Polynomial TensorProduct

theorem GlobalTheory.PDA.stdPoly_two : (stdPoly (ZMod 2)).e 1 ^ 2 = 0 ∧ (stdPoly (ZMod 2)).e 2 ≠ 0 := by sorry
