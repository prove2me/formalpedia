-- Prove2me | Theorems.hex_ac.hex_e0.Thm_LateralTheory_EtaleFoundations_pa_sec_map_id
-- name    : LateralTheory.EtaleFoundations.pa_sec_map_id
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:26:04.547578+00:00
-- url     : https://prove2.me/theorems/ace0905d-22b3-5434-b07c-3b820ff04d94
-- title:
--   Etale Foundations: pa sec map id
-- statement:
--   The Etale Foundations construction uses the pa sec map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPairAssocPf.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TPairAssocPf.lean#L33-L34

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f0.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleTwistedCupAssocOfTwistedPairingExistsAssoc
import Definitions.hex_85.hex_a7.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairTwistResolutionMul
import Definitions.hex_72.hex_6a.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairProductAssociative
import Definitions.hex_76.hex_f8.Def_Development_EtaleCohomology_TateTwists_EtaleTwistResolutionUniversalExtension
import Definitions.hex_d2.hex_ba.Def_Development_EtaleCohomology_TateTwists_EtaleCupProductNaturalInCoefficients
import Definitions.hex_0c.hex_2a.Def_Development_EtaleCohomology_TateTwists_EtaleCochainCupAssociativeOfPairing
import Definitions.hex_42.hex_c5.Def_Development_EtaleCohomology_TateTwists_TPairAssocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.pa_sec_map_id {R : Type} [CommRing R] {F : Shv R} {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (𝟙 F) x = x := by sorry
