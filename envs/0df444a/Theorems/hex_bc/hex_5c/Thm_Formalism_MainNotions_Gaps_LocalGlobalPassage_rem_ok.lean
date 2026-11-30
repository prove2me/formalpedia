-- Prove2me | Theorems.hex_bc.hex_5c.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_rem_ok
-- name    : Formalism.MainNotions.Gaps.LocalGlobalPassage.rem_ok
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:58:52.927267+00:00
-- url     : https://prove2.me/theorems/bc5ca344-1688-5282-8625-3a68cad98169
-- title:
--   Local Global Passage: rem ok
-- statement:
--   The Local Global Passage construction uses the rem ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/WeightParameterMemUnitInterval.lean#L1416-L1430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/WeightParameterMemUnitInterval.lean#L1416-L1430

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues (vw conjPl)
open Formalism.EigenvalueLevelCeiling (lix cut sc IsLatIn plc)
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ}

theorem Formalism.MainNotions.Gaps.LocalGlobalPassage.rem_ok {v : HeightOneSpectrum (𝓞 K)} {M Th : Submodule (𝓞 K) (Fin n → K)} {E : ℕ} {ρ : ℝ}
    (h : RemOK v M Th E ρ) : RemOK v M Th E (rem v M Th E) := by sorry
