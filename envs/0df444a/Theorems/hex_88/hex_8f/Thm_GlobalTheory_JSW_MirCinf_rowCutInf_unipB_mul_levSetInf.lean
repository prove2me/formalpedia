-- Prove2me | Theorems.hex_88.hex_8f.Thm_GlobalTheory_JSW_MirCinf_rowCutInf_unipB_mul_levSetInf
-- name    : GlobalTheory.JSW.MirCinf.rowCutInf_unipB_mul_levSetInf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:57:57.035855+00:00
-- url     : https://prove2.me/theorems/888fe527-19cc-55a7-bb6c-46348760c70a
-- title:
--   Mir Cinf: row Cut Inf unip B mul lev Set Inf
-- statement:
--   The Mir Cinf construction uses the row Cut Inf unip B mul lev Set Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTruncatedRowUnipotentInvariantNonzero.lean#L9-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanTruncatedRowUnipotentInvariantNonzero.lean#L9-L35

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_81.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowCutUnipBMulLevSet
import Definitions.hex_9f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTruncatedRowUnipotentInvariantNonzero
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
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf

theorem GlobalTheory.JSW.MirCinf.rowCutInf_unipB_mul_levSetInf : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (ρ : Fin n),
    ∀ g ∈ levSetInf E n (ρ + 1),
    (∀ u ∈ GlobalTheory.SmGL.unipB (Cinf E) (Fin n), rowCutInf ρ ((u * g : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) =
      rowCutInf ρ (g : Matrix (Fin n) (Fin n) (Cinf E))) ∧
    ∀ w, ∃ j, j ≤ ρ ∧ rowCutInf ρ (g : Matrix (Fin n) (Fin n) (Cinf E)) j w ≠ 0 := by sorry
