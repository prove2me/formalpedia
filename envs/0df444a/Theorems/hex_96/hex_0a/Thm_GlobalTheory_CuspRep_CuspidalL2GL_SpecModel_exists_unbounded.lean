-- Prove2me | Theorems.hex_96.hex_0a.Thm_GlobalTheory_CuspRep_CuspidalL2GL_SpecModel_exists_unbounded
-- name    : GlobalTheory.CuspRep.CuspidalL2GL.SpecModel.exists_unbounded
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:18:11.179488+00:00
-- url     : https://prove2.me/theorems/960adda7-63ae-5439-a565-74efa486ffe9
-- title:
--   Spec Model: exists unbounded
-- statement:
--   The Spec Model construction uses the exists unbounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/NotIsFinitePartOfBot.lean#L142-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/NotIsFinitePartOfBot.lean#L142-L160

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.IdeleCovolume
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspRep.CuspidalL2GL.SpecModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CuspRep.CuspidalL2GL.SpecModel.exists_unbounded : ∃ φ : Sm E 1, IsCuspForm φ ∧ ¬ ∃ C : ℝ, ∀ g, ‖φ.1 g‖ ≤ C := by sorry
