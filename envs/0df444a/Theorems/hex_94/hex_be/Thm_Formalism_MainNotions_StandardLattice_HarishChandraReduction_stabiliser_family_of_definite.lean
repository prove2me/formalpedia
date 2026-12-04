-- Prove2me | Theorems.hex_94.hex_be.Thm_Formalism_MainNotions_StandardLattice_HarishChandraReduction_stabiliser_family_of_definite
-- name    : Formalism.MainNotions.StandardLattice.HarishChandraReduction.stabiliser_family_of_definite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:45:46.629063+00:00
-- url     : https://prove2.me/theorems/94be9eac-0d1c-53cf-82a9-81c3ce947225
-- title:
--   Harish Chandra Reduction: stabiliser family of definite
-- statement:
--   The Harish Chandra Reduction construction uses the stabiliser family of definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeFamilyOfFormalDegreeInput.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeFamilyOfFormalDegreeInput.lean#L118-L119

import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_6b.hex_ae.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_DivisionRationalLattice
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_17.hex_86.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_LocalEndomorphismContinuous
import Definitions.hex_86.hex_a0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfFormalDegreeInput
import Theorems.hex_02.hex_45.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_stabiliser_family_of_definite
import Theorems.hex_13.hex_12.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_stabiliser_family_of_definite
import Theorems.hex_de.hex_b2.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_stabiliser_family_of_definite
import Theorems.hex_d7.hex_e6.Thm_Formalism_MainNotions_flipTwoThree_stabiliser_family_of_definite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.StandardLattice.HarishChandraReduction
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.StandardLattice.HarishChandraReduction.stabiliser_family_of_definite (hF : ∀ x (i : Fm.Ix x), PlaceDegreeData.DiscreteSeriesLowestKTypeFormula (Fm.D x i)) (hL : DiscreteSeriesWeylDimension.LowKMultOne) : FamilyTheoremThreeAdmitted Fm := by sorry
