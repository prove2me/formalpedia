-- Prove2me | Theorems.hex_81.hex_98.Thm_P2M_GlobalTheory_LocOver_Check_img_one__1bb3ced53631
-- name    : P2M_GlobalTheory_LocOver_Check_img_one__1bb3ced53631
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:45.504059+00:00
-- url     : https://prove2.me/theorems/81981aca-4dd6-5811-b1c7-e8b024173c32
-- title:
--   P2 M Global Theory Loc Over Check img one  1bb3ced53631: P2 M Global Theory Loc Over Check img one  1bb3ced53631
-- statement:
--   The P2 M Global Theory Loc Over Check img one  1bb3ced53631 construction uses the P2 M Global Theory Loc Over Check img one  1bb3ced53631 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/OverOfIsTermOver.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/OverOfIsTermOver.lean#L47-L48

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_07.hex_41.Def_Development_AbelianVarietyTheory_Counterexamples_TransversalityLocal_FramePairFixatorUnitaryAndFixesFrame
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_c0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OverOfIsTermOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.Check
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.NonGenericLocalCheck
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {r : ℕ}

theorem P2M_GlobalTheory_LocOver_Check_img_one__1bb3ced53631 (Λ : Submodule M.L.O V) : img (1 : V ≃ₗ[E] V) Λ = Λ := by sorry

alias «GlobalTheory».«LocOver».«Check».«img_one'» := P2M_GlobalTheory_LocOver_Check_img_one__1bb3ced53631
