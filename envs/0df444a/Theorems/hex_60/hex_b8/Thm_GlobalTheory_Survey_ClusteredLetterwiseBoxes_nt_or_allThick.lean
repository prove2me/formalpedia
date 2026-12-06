-- Prove2me | Theorems.hex_60.hex_b8.Thm_GlobalTheory_Survey_ClusteredLetterwiseBoxes_nt_or_allThick
-- name    : GlobalTheory.Survey.ClusteredLetterwiseBoxes.nt_or_allThick
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:21:36.648458+00:00
-- url     : https://prove2.me/theorems/60b81c7a-0235-5562-afa7-79de718375e4
-- title:
--   Clustered Letterwise Boxes: nt or all Thick
-- statement:
--   The Clustered Letterwise Boxes construction uses the nt or all Thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/ClusteredLetterwiseBoxes.lean#L41-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/ClusteredLetterwiseBoxes.lean#L41-L77

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_4c.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ExtendedRepresentation
import Definitions.hex_fd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousTwistedDualRhoO
import Definitions.hex_18.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThickLetterWordHypothesesOfCommonConditions
import Definitions.hex_67.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingWordHypothesesEveryLatticeSurjection
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_4a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobGIsArithFrobAndSign
import Definitions.hex_84.hex_ee.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_ClusteredLetterwiseBoxes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.ClusteredLetterwiseBoxes
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.HTW
  GlobalTheory.HTW.Rec

theorem GlobalTheory.Survey.ClusteredLetterwiseBoxes.nt_or_allThick {n : ℕ} [NeZero n] (l d : ℕ) (Wd : NWord n)
    (hT : ∀ a, ThickN Wd.b Wd.η Wd.sz a ∨ Wd.sz a ≤ Wd.w) (hA : Rec.WordsAT l Wd d) :
    Rec.WordsNT Wd ∨ ∀ a, ThickN Wd.b Wd.η Wd.sz a := by sorry
