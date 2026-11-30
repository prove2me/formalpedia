-- Prove2me | Theorems.hex_a0.hex_71.Thm_GlobalTheory_T_lowest_type_parameter_ascent
-- name    : GlobalTheory.T.lowest_type_parameter_ascent
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:42:36.99229+00:00
-- url     : https://prove2.me/theorems/a07109e2-3a73-557b-b97c-aed2f14a8af5
-- title:
--   T: lowest type parameter ascent
-- statement:
--   The T construction uses the lowest type parameter ascent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestTypeParameterAscentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestTypeParameterAscentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestTypeParameterAscent
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestTypeParameterAscentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lowest_type_parameter_ascent : ∀ (n : ℕ), 1 ≤ n → ∀ (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (m : ℤ) (π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Ext ε m π' π → ∀ lam' : Fin n → ℝ, IsParS lam' → (∃ S : Submodule ℂ H, IsKTypeS ε lam' π' (lowCh ε lam') S) → IsParU (fun a => lam' a + (m : ℝ) / n) ∧ ∑ a, (lam' a + (m : ℝ) / n) = (m : ℝ) := by sorry
