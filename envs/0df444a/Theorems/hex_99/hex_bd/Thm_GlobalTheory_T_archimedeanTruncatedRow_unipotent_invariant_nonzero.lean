-- Prove2me | Theorems.hex_99.hex_bd.Thm_GlobalTheory_T_archimedeanTruncatedRow_unipotent_invariant_nonzero
-- name    : GlobalTheory.T.archimedeanTruncatedRow_unipotent_invariant_nonzero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:38:41.770578+00:00
-- url     : https://prove2.me/theorems/99bd32ed-a79a-527a-ac88-f76a5565079e
-- title:
--   T: archimedean Truncated Row unipotent invariant nonzero
-- statement:
--   The T construction uses the archimedean Truncated Row unipotent invariant nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTruncatedRowUnipotentInvariantNonzeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTruncatedRowUnipotentInvariantNonzeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTruncatedRowUnipotentInvariantNonzero
import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_e0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTruncatedRowUnipotentInvariantNonzeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.archimedeanTruncatedRow_unipotent_invariant_nonzero : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (ρ : Fin n), ∀ g ∈ levSetInf E n (ρ + 1), (∀ u ∈ GlobalTheory.SmGL.unipB (Cinf E) (Fin n), rowCutInf ρ ((u * g : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) = rowCutInf ρ (g : Matrix (Fin n) (Fin n) (Cinf E))) ∧ ∀ w, ∃ j, j ≤ ρ ∧ rowCutInf ρ (g : Matrix (Fin n) (Fin n) (Cinf E)) j w ≠ 0 := by sorry
