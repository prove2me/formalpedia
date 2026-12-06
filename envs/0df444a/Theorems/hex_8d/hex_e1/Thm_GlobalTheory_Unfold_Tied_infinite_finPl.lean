-- Prove2me | Theorems.hex_8d.hex_e1.Thm_GlobalTheory_Unfold_Tied_infinite_finPl
-- name    : GlobalTheory.Unfold.Tied.infinite_finPl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:01:14.853717+00:00
-- url     : https://prove2.me/theorems/8de131f5-52eb-5b83-82c4-5fe2341a9402
-- title:
--   Tied: infinite fin Pl
-- statement:
--   The Tied construction uses the infinite fin Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnfoldingIdentityMatchedFamilyClosedTerms.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnfoldingIdentityMatchedFamilyClosedTerms.lean#L17-L29

import Mathlib
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_b1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassGenusLocalDataProductLocalWeightsStatement
import Definitions.hex_56.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowWeightsLocalOrbitsSumEqGenusMassStatement
import Definitions.hex_31.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRelevantPairStatement
import Definitions.hex_90.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnfoldingIdentityMatchedFamilyClosedTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs Formalism.FourierDecayAlt GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Tied

theorem GlobalTheory.Unfold.Tied.infinite_finPl (K : Type) [Field K] [NumberField K] : Infinite (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := by sorry
