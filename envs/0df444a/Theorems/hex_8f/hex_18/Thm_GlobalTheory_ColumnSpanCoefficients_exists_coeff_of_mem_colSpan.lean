-- Prove2me | Theorems.hex_8f.hex_18.Thm_GlobalTheory_ColumnSpanCoefficients_exists_coeff_of_mem_colSpan
-- name    : GlobalTheory.ColumnSpanCoefficients.exists_coeff_of_mem_colSpan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T22:48:51.252144+00:00
-- url     : https://prove2.me/theorems/8f1899ae-c788-58e9-a0bf-f244a877b6c5
-- title:
--   Column Span Coefficients: exists coeff of mem col Span
-- statement:
--   The Column Span Coefficients construction uses the exists coeff of mem col Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoeffOfMemColSpan.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoeffOfMemColSpan.lean#L9-L33

import Mathlib
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_f7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffOfMemColSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SiegelSet GlobalTheory.StdPar
open scoped TensorProduct
open GlobalTheory GlobalTheory.ColumnSpanCoefficients

theorem GlobalTheory.ColumnSpanCoefficients.exists_coeff_of_mem_colSpan {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {n r s : ℕ} (hs : s ≤ r) (X : Matrix (Fin n) (Fin r) E) (I : Set (Fin r)) (P : Fin s → Prop)
    (hI : ∀ i ∈ I, ∃ j : Fin s, Fin.castLE hs j = i ∧ P j) {y : Fin n → AF F ⊗[F] E} (hy : y ∈ colSpan F X I) :
    ∃ a : Fin s → AF F ⊗[F] E, (∀ j, ¬ P j → a j = 0) ∧ adMat F (X.submatrix id (Fin.castLE hs)) *ᵥ a = y := by sorry
