-- Prove2me | Theorems.hex_db.hex_4a.Thm_GlobalTheory_EtC_rAug_comp_toZ_eq_zero_of_kill
-- name    : GlobalTheory.EtC.rAug_comp_toZ_eq_zero_of_kill
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T01:27:49.277918+00:00
-- url     : https://prove2.me/theorems/db4ac9c2-a472-569a-94f4-a3b421493074
-- title:
--   Et C: r Aug comp to Z eq zero of kill
-- statement:
--   The Et C construction uses the r Aug comp to Z eq zero of kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearResolutionMapCohomologyEqZeroOfKill.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearResolutionMapCohomologyEqZeroOfKill.lean#L18-L37

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrPreservesHomology
import Definitions.hex_be.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImageCocycleSemilinearSheafComplexMapStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_62.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendChainMapAlongQuasiIsoKInjectiveStatement
import Definitions.hex_e6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorialStatement
import Definitions.hex_53.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexSemilinearMapCompBijectiveStatement
import Definitions.hex_50.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsInjectiveSheafAcyclicStatement
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicResolutionComputesEtaleCohomologyStatement
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearResolutionMapCohomologyEqZeroOfKill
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
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.rAug_comp_toZ_eq_zero_of_kill (S : Type) [CommRing S] (F : Shv S) (R : Type) [CommRing R] (G : Shv R) (δ : SemiMap (res S F) (res R G))
    (hδ : ∀ (U : Scheme.{0}) (a : Sec F U), δ.app U 0 (Sec.map (resι S F) a) = 0) :
    rAug (Int.castRingHom S) (resAug F) ≫ δ.toZ = 0 := by sorry
