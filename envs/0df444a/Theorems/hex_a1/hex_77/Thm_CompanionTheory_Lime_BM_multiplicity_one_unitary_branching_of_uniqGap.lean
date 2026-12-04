-- Prove2me | Theorems.hex_a1.hex_77.Thm_CompanionTheory_Lime_BM_multiplicity_one_unitary_branching_of_uniqGap
-- name    : CompanionTheory.Lime.BM.multiplicity_one_unitary_branching_of_uniqGap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:27:48.931933+00:00
-- url     : https://prove2.me/theorems/a177c751-a3f7-57ff-a38e-8cc322a346fe
-- title:
--   BM: multiplicity one unitary branching of uniq Gap
-- statement:
--   The BM construction uses the multiplicity one unitary branching of uniq Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/MultiplicityOneUnitaryBranchingOfUniqGap.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/MultiplicityOneUnitaryBranchingOfUniqGap.lean#L10-L26

import Definitions.hex_13.hex_73.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AtFormAdmOneOfSteps
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Definitions.hex_2a.hex_eb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AIsL
import Definitions.hex_51.hex_1d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfUniqGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants

theorem CompanionTheory.Lime.BM.multiplicity_one_unitary_branching_of_uniqGap (hJ : UniqGap) (D : D7) (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D) : LocalBesselAndTopKernel.MultiplicityOneUnitaryBranching D := by sorry
