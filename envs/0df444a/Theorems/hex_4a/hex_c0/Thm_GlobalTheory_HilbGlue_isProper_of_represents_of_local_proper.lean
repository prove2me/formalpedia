-- Prove2me | Theorems.hex_4a.hex_c0.Thm_GlobalTheory_HilbGlue_isProper_of_represents_of_local_proper
-- name    : GlobalTheory.HilbGlue.isProper_of_represents_of_local_proper
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:10:22.222605+00:00
-- url     : https://prove2.me/theorems/4ac08035-9657-5fc3-8980-d04d4562a315
-- title:
--   Hilb Glue: is Proper of represents of local proper
-- statement:
--   The Hilb Glue construction uses the is Proper of represents of local proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperOfRepresentsHilbertFunctorOfLocal.lean#L8-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperOfRepresentsHilbertFunctorOfLocal.lean#L8-L52

import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapEqKerIff
import Definitions.hex_36.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperOfRepresentsHilbertFunctorOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTheory.HilbertSch GlobalTheory.HilbGlue
open GlobalTheory GlobalTheory.HilbGlue

theorem GlobalTheory.HilbGlue.isProper_of_represents_of_local_proper : ∀ {S Z : Scheme.{0}} (z : Z ⟶ S) (r : ℕ) (H : Scheme.{0}) (u : GlobalTheory.HilbGlue.HPt z r H), (∀ (T : Scheme.{0}) (x : GlobalTheory.HilbGlue.HPt z r T), ∃! c : T ⟶ H, GlobalTheory.HilbGlue.HPt.map c u = x) → (∀ s : S, ∃ W : S.Opens, s ∈ W ∧ ∃ (T : Scheme.{0}) (y : GlobalTheory.HilbGlue.HPt z r T) (π : T ⟶ W.toScheme), IsProper π ∧ y.1 = π ≫ W.ι ∧ ∀ (Y : Scheme.{0}) (x : GlobalTheory.HilbGlue.HPt z r Y) (b : Y ⟶ W.toScheme), x.1 = b ≫ W.ι → ∃! c : Y ⟶ T, GlobalTheory.HilbGlue.HPt.map c y = x) → IsProper u.1 := by sorry
