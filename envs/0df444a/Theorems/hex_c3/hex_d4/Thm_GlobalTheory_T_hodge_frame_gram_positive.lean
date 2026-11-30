-- Prove2me | Theorems.hex_c3.hex_d4.Thm_GlobalTheory_T_hodge_frame_gram_positive
-- name    : GlobalTheory.T.hodge_frame_gram_positive
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:02:47.647424+00:00
-- url     : https://prove2.me/theorems/c3d4a075-a1b2-4103-b82e-1ea8c57fcd00
-- title:
--   T: hodge frame gram positive
-- statement:
--   The T construction uses the hodge frame gram positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameGramPositiveStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameGramPositiveStatement.lean#L8-L12

import Mathlib
import Definitions.hex_25.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameGramPositive
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_92.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameGramPositiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodge_frame_gram_positive : ∀ (ι : Type) [Fintype ι] (p q : ℕ) (U : Set (ι → ℂ))
    (ψ : (ι → ℂ) → Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℂ) (a b : ℝ),
    IsHodgeFrame U ψ → 0 < a → 0 < b →
      IsPosFrame U (fun x => (a : ℂ) • quotGram (ψ x)) ∧ IsPosFrame U (fun x => (b : ℂ) • -subGram (ψ x)) := by sorry
