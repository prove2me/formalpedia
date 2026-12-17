-- Prove2me | Theorems.hex_7b.hex_01.Thm_UpperTheory_Top_classSel
-- name    : UpperTheory.Top.classSel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:39:20.389546+00:00
-- url     : https://prove2.me/theorems/7b01a021-617c-563e-a16c-a149209f8729
-- title:
--   Top: class Sel
-- statement:
--   The Top construction uses the class Sel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/ClassSel.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/ClassSel.lean#L14-L28

import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_f9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsClassSelOfRowL
import Definitions.hex_67.hex_8d.Def_Development_AutomorphicArithmetic_CharacterBoxes_ObjCTrue
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AddLargeBaseCoreSlotStatement
import Definitions.hex_e6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberTopFinalContextParameters
import Definitions.hex_4a.hex_c8.Def_Development_AutomorphicArithmetic_CharacterBoxes_ClassSel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc NumberField IsDedekindDomain
open UpperTheory UpperTheory.Top

theorem UpperTheory.Top.classSel : StandardLattice.SiegelMassRatioCM → (∀ D : D7, StandardLattice.VolTie D → StandardLattice.VolumeRatio₂ D) → ∀ (KP : ∀ B : Base, Fr B.toPre → Prop) (Q Q' : V4.Slot) (Bd : BdT) (Lk : LkT Bd) (H : ∀ 𝒜 : FamClass, RawSel Bd 𝒜 → Prop) (cT : ℝ → ℝ → ℝ), (DC.MinkDiv → GroupRetwisting.BaseCond KP ∧ GroupRetwisting.FirstG KP Q ∧ GroupRetwisting.ExportF KP Q ∧ GroupRetwisting.SecondG KP Q Q') → ExBL KP Q Q' Lk → RowL KP Q Q' Lk H → ∃ (𝒜 : FamClass) (σ : RawSel Bd 𝒜), (DC.MinkDiv → ExD 𝒜 cT) ∧ (∀ (eps : ℝ) (Fm : FamP eps), 𝒜 Fm → DQ.Duty7 Fm ∧ DQ.MtStableF Fm) ∧ IsSel Q' Lk (fun _ _ _ _ _ => True) 𝒜 σ ∧ H 𝒜 σ := by sorry
