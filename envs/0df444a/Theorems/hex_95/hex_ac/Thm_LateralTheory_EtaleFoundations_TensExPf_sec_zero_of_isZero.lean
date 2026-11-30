-- Prove2me | Theorems.hex_95.hex_ac.Thm_LateralTheory_EtaleFoundations_TensExPf_sec_zero_of_isZero
-- name    : LateralTheory.EtaleFoundations.TensExPf.sec_zero_of_isZero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:30:09.134118+00:00
-- url     : https://prove2.me/theorems/95ac8080-c3c6-55c8-8119-0f26eb550503
-- title:
--   Tens Ex Pf: sec zero of is Zero
-- statement:
--   The Tens Ex Pf construction uses the sec zero of is Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistMultiplicationTensorExistsOfComple.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistMultiplicationTensorExistsOfComple.lean#L17-L20

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_9d.hex_9b.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistTensorIsoOfGeneratorMapIso
import Definitions.hex_04.hex_18.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistMultiplicationTensorExistsOfComple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensExPf
open LateralTheory.EtaleFoundations.TwMulPf
open scoped TensorProduct DirectSum
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.TensExPf.sec_zero_of_isZero {Z : Shv R} (hZ : IsZero Z) {U : Scheme.{0}} (y : Sec Z U) : y = 0 := by sorry
