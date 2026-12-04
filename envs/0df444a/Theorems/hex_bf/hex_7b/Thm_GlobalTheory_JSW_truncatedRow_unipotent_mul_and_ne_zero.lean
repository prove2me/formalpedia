-- Prove2me | Theorems.hex_bf.hex_7b.Thm_GlobalTheory_JSW_truncatedRow_unipotent_mul_and_ne_zero
-- name    : GlobalTheory.JSW.truncatedRow_unipotent_mul_and_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:31.469026+00:00
-- url     : https://prove2.me/theorems/bf7bd9b7-3d7e-5f1d-a50b-012f77bb53c9
-- title:
--   JSW: truncated Row unipotent mul and ne zero
-- statement:
--   The JSW construction uses the truncated Row unipotent mul and ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowCutUnipBMulLevSet.lean#L9-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowCutUnipBMulLevSet.lean#L9-L42

import Mathlib
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Definitions.hex_62.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroupStatement
import Definitions.hex_81.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowCutUnipBMulLevSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.JSW
open scoped FourierTransform ContDiff
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.truncatedRow_unipotent_mul_and_ne_zero : ∀ (n : ℕ) (ρ : Fin n), ∀ g ∈ levSet n (ρ + 1),
    (∀ u ∈ GlobalTheory.SmGL.unipB ℂ (Fin n), rowCut ρ ((u * g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      rowCut ρ (g : Matrix (Fin n) (Fin n) ℂ)) ∧
    ∃ j, j ≤ ρ ∧ rowCut ρ (g : Matrix (Fin n) (Fin n) ℂ) j ≠ 0 := by sorry
