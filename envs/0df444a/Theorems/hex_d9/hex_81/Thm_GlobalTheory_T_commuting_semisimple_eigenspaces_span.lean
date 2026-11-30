-- Prove2me | Theorems.hex_d9.hex_81.Thm_GlobalTheory_T_commuting_semisimple_eigenspaces_span
-- name    : GlobalTheory.T.commuting_semisimple_eigenspaces_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:25:41.262831+00:00
-- url     : https://prove2.me/theorems/d9817824-f6e0-4c59-ac39-5318adda7ca4
-- title:
--   T: commuting semisimple eigenspaces span
-- statement:
--   The T construction uses the commuting semisimple eigenspaces span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutingSemisimpleEigenspacesSpanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutingSemisimpleEigenspacesSpanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_be.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingSemisimpleEigenspacesSpan
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_51.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingSemisimpleEigenspacesSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.commuting_semisimple_eigenspaces_span : ∀ (C : Type) [Field C] [IsAlgClosed C] (V : Type) [AddCommGroup V] [Module C V] [FiniteDimensional C V] (I : Type) (T : I → Module.End C V), (∀ a b, Commute (T a) (T b)) → (∀ a, ∃ f : Polynomial C, f.Separable ∧ Polynomial.aeval (T a) f = 0) → (⨆ χ : I → C, ⨅ a : I, Module.End.eigenspace (T a) (χ a)) = ⊤ := by sorry
