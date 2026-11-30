-- Prove2me | Theorems.hex_76.hex_51.Thm_GlobalTheory_CellDens_Deriv_wC_apply
-- name    : GlobalTheory.CellDens.Deriv.wC_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:40:55.799267+00:00
-- url     : https://prove2.me/theorems/7651eea8-c849-5668-b335-97e406e2e5e6
-- title:
--   Deriv: w C apply
-- statement:
--   The Deriv construction uses the w C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellExponentialChartStrictDifferentiableSumma.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellExponentialChartStrictDifferentiableSumma.lean#L35-L43

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_0a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellExponentialChartStrictDifferentiableSumma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.Deriv

theorem GlobalTheory.CellDens.Deriv.wC_apply (k r : ℕ) (i j : Fin (2 * r + k + 1)) :
    wC k r i j = if i = sg k r j then 1 else 0 := by sorry
