-- Prove2me | Theorems.hex_92.hex_d4.Thm_Formalism_MainNotions_StandardLattice_HarishChandraReduction_familyWeylLaw_of_inputs
-- name    : Formalism.MainNotions.StandardLattice.HarishChandraReduction.familyWeylLaw_of_inputs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:45:19.28148+00:00
-- url     : https://prove2.me/theorems/92d41848-21f8-535f-86a1-81913ceaf70f
-- title:
--   Harish Chandra Reduction: family Weyl Law of inputs
-- statement:
--   The Harish Chandra Reduction construction uses the family Weyl Law of inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeFamilyOfFormalDegreeInput.lean#L170-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeFamilyOfFormalDegreeInput.lean#L170-L175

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
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]

theorem Formalism.MainNotions.StandardLattice.HarishChandraReduction.familyWeylLaw_of_inputs (tVol : flipTwoThree.fam0 Fm VolTie) (hV : flipTwoThree.fam0 Fm Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.VolRatioTrue)
    (hI2 : flipTwoThree.fam0 Fm fun D => Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ClassItemsAt D 2)
    (hHC : ∀ x (i : Fm.Ix x), Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.HCFormalDegree (Fm.D x i)) (hL : DiscreteSeriesWeylDimension.LowKMultOne)
    (hE : DiscreteSeriesWeylDimension.DiscreteSeriesExists) : PartFiveFamilyBounds Fm := by sorry
