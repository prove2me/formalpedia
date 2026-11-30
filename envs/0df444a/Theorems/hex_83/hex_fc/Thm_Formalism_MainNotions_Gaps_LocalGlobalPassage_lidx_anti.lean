-- Prove2me | Theorems.hex_83.hex_fc.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_lidx_anti
-- name    : Formalism.MainNotions.Gaps.LocalGlobalPassage.lidx_anti
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:11.670902+00:00
-- url     : https://prove2.me/theorems/83fc777f-174b-531c-a30f-a8facabee041
-- title:
--   Local Global Passage: lidx anti
-- statement:
--   The Local Global Passage construction uses the lidx anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/WeightParameterMemUnitInterval.lean#L1161-L1174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/WeightParameterMemUnitInterval.lean#L1161-L1174

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_78.hex_e6.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_isLatIn_cut
import Theorems.hex_fd.hex_f1.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_mem_sc_inv
import Theorems.hex_35.hex_06.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_qlen_anti_right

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
open Formalism.EigenvalueLevelCeiling Formalism.DivisionValues
open Formalism.EigenvalueLevelCeiling.ThreeFormsAlt (mem_sc_inv isLatIn_cut qlen_anti_right)
variable {R K V : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]

theorem Formalism.MainNotions.Gaps.LocalGlobalPassage.lidx_anti (p : Ideal R) [p.IsPrime] (W : Submodule K V) {A B' B : Submodule R V} (hA : A.FG)
    (hAW : Submodule.span K (A : Set V) = W) (hB'W : Submodule.span K (B' : Set V) = W) (hB'A : B' ≤ A) (hB : B' ≤ B) :
    lidx p A B ≤ lidx p A B' := by sorry
