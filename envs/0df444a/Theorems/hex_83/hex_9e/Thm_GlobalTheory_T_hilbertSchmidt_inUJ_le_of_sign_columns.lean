-- Prove2me | Theorems.hex_83.hex_9e.Thm_GlobalTheory_T_hilbertSchmidt_inUJ_le_of_sign_columns
-- name    : GlobalTheory.T.hilbertSchmidt_inUJ_le_of_sign_columns
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:40:00.037131+00:00
-- url     : https://prove2.me/theorems/839eea93-6626-56de-a305-0042acf647a3
-- title:
--   T: hilbert Schmidt in UJ le of sign columns
-- statement:
--   The T construction uses the hilbert Schmidt in UJ le of sign columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HilbertSchmidtInUJLeOfSignColumnsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HilbertSchmidtInUJLeOfSignColumnsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtInUJLeOfSignColumns
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_33.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HilbertSchmidtInUJLeOfSignColumnsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hilbertSchmidt_inUJ_le_of_sign_columns : ∀ (n : ℕ) (ε : Fin n → Bool) (s : Bool) (h : Matrix (Fin n) (Fin n) ℂ), inUJ ε h → hs h ≤ n + 4 * ∑ i, ∑ j ∈ univ.filter (fun j => ε j = s), ‖h i j‖ ^ 2 := by sorry
