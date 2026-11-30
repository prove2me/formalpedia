-- Prove2me | Theorems.hex_50.hex_ac.Thm_GlobalTheory_T_holomorphic_log_on_convex
-- name    : GlobalTheory.T.holomorphic_log_on_convex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:04:01.266553+00:00
-- url     : https://prove2.me/theorems/50acf2f8-b8dd-4f91-ae1c-ae9201c4e3b4
-- title:
--   T: holomorphic log on convex
-- statement:
--   The T construction uses the holomorphic log on convex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLogOnConvexStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLogOnConvexStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvex
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_66.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.holomorphic_log_on_convex : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {S : Set F}, Convex ℝ S → IsOpen S → ∀ f : F → ℂ, DifferentiableOn ℂ f S → (∀ x ∈ S, f x ≠ 0) → ∃ L : F → ℂ, DifferentiableOn ℂ L S ∧ ∀ x ∈ S, f x = Complex.exp (L x) := by sorry
