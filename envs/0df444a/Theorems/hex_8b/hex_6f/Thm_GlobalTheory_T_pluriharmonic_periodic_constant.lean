-- Prove2me | Theorems.hex_8b.hex_6f.Thm_GlobalTheory_T_pluriharmonic_periodic_constant
-- name    : GlobalTheory.T.pluriharmonic_periodic_constant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:32:48.47262+00:00
-- url     : https://prove2.me/theorems/8b6fa3bb-2223-4726-85de-a06dd328fa40
-- title:
--   T: pluriharmonic periodic constant
-- statement:
--   The T construction uses the pluriharmonic periodic constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicPeriodicConstantStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicPeriodicConstantStatement.lean#L8-L9

import Mathlib
import Definitions.hex_83.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicPeriodicConstant
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ba.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicPeriodicConstantStatement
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

theorem GlobalTheory.T.pluriharmonic_periodic_constant : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : V → ℝ) (K Λ : Set V), ContDiff ℝ 1 f → (∀ a : V, Differentiable ℂ (fun z => ((fderiv ℝ f z a : ℝ) : ℂ) - Complex.I * ((fderiv ℝ f z (Complex.I • a) : ℝ) : ℂ))) → IsCompact K → (∀ l ∈ Λ, ∀ z, f (z + l) = f z) → (∀ z, ∃ k ∈ K, ∃ l ∈ Λ, z = k + l) → ∀ z, f z = f 0 := by sorry
