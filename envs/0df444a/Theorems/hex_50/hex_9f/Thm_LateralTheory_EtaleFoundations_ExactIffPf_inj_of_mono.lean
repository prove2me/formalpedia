-- Prove2me | Theorems.hex_50.hex_9f.Thm_LateralTheory_EtaleFoundations_ExactIffPf_inj_of_mono
-- name    : LateralTheory.EtaleFoundations.ExactIffPf.inj_of_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:43.726982+00:00
-- url     : https://prove2.me/theorems/509f37f0-3663-59d5-aed3-2176b92522a6
-- title:
--   Exact Iff Pf: inj of mono
-- statement:
--   The Exact Iff Pf construction uses the inj of mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafShortComplexExactIffLocalLiftsHolds.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafShortComplexExactIffLocalLiftsHolds.lean#L11-L15

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_3a.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocallyLifts
import Definitions.hex_28.hex_6d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocalLiftsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ExactIffPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.ExactIffPf.inj_of_mono {F G : Shv R} (φ : F ⟶ G) [Mono φ] (U : Scheme.{0}) :
    Function.Injective (Sec.map φ (U := U)) := by sorry
