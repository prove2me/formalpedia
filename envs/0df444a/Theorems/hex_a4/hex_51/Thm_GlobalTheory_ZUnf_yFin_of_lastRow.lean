-- Prove2me | Theorems.hex_a4.hex_51.Thm_GlobalTheory_ZUnf_yFin_of_lastRow
-- name    : GlobalTheory.ZUnf.yFin_of_lastRow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:54:35.992284+00:00
-- url     : https://prove2.me/theorems/a451de9c-59f0-583d-97f2-1715af876340
-- title:
--   ZUnf: y Fin of last Row
-- statement:
--   The ZUnf construction uses the y Fin of last Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WtOfLastRowOfDetPow.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WtOfLastRowOfDetPow.lean#L27-L28

import Mathlib
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTermZero
import Definitions.hex_4a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WtOfLastRowOfDetPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.RSJ
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.ZUnf
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m : ℕ}

theorem GlobalTheory.ZUnf.yFin_of_lastRow {g g' : GA E (m + 1)} (h : GlobalTheory.ZEul.lastRow g' = GlobalTheory.ZEul.lastRow g) : yFin g' = yFin g := by sorry
