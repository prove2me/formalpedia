-- Prove2me | Theorems.hex_d4.hex_f5.Thm_P2M_Formalism_MainNotions_Gaps_LocalGlobalPassage_mem_localization_iff_mem_span__e0c7a7b9b0b9
-- name    : P2M_Formalism_MainNotions_Gaps_LocalGlobalPassage_mem_localization_iff_mem_span__e0c7a7b9b0b9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:03:47.394556+00:00
-- url     : https://prove2.me/theorems/d4f57556-6312-5959-984c-83dd466e5d95
-- title:
--   P2 M Formalism Main Notions Gaps Local Global Passage mem localization iff mem span  e0c7a7b9b0b9: P2 M Formalism Main Notions Gaps Local Global Passage mem localization iff mem span  e0c7a7b9b0b9
-- statement:
--   The P2 M Formalism Main Notions Gaps Local Global Passage mem localization iff mem span  e0c7a7b9b0b9 construction uses the P2 M Formalism Main Notions Gaps Local Global Passage mem localization iff mem span  e0c7a7b9b0b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/WeightParameterMemUnitInterval.lean#L239-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/WeightParameterMemUnitInterval.lean#L239-L267

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)

theorem P2M_Formalism_MainNotions_Gaps_LocalGlobalPassage_mem_localization_iff_mem_span__e0c7a7b9b0b9 (M : Submodule R F) (x : F) :
    x ∈ localization₂ v.asIdeal M ↔ x ∈ Submodule.span (OOv (K := K) v) (M : Set F) := by sorry

alias «Formalism».«MainNotions».«Gaps».«LocalGlobalPassage».«mem_localization_iff_mem_span'» := P2M_Formalism_MainNotions_Gaps_LocalGlobalPassage_mem_localization_iff_mem_span__e0c7a7b9b0b9
