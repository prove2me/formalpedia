-- Prove2me | Theorems.hex_89.hex_f7.Thm_GlobalTheory_JSW_norm_toL_mul_le
-- name    : GlobalTheory.JSW.norm_toL_mul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T17:50:12.550145+00:00
-- url     : https://prove2.me/theorems/89f72f99-f5c5-531f-a878-f090ab30f0fd
-- title:
--   JSW: norm to L mul le
-- statement:
--   The JSW construction uses the norm to L mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormFderivChartLeOfBoundedLieDerivatives.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormFderivChartLeOfBoundedLieDerivatives.lean#L10-L22

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_cf.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormFderivChartLeOfBoundedLieDerivatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW

theorem GlobalTheory.JSW.norm_toL_mul_le {E : Type} [Field E] [NumberField E] {a : ℕ} (A : Matrix (Fin a) (Fin a) (Cinf E)) (B : Lie E a) :
    ‖toL (A * Matrix.of B)‖ ≤ a * (‖toL A‖ * ‖B‖) := by sorry
