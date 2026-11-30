-- Prove2me | Theorems.hex_7b.hex_53.Thm_GlobalTheory_CellDens_Deriv_dg_contOn
-- name    : GlobalTheory.CellDens.Deriv.dg_contOn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:41:16.985972+00:00
-- url     : https://prove2.me/theorems/7b531ba9-f827-563d-b07c-acf1263c3be0
-- title:
--   Deriv: dg cont On
-- statement:
--   The Deriv construction uses the dg cont On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellExponentialChartStrictDifferentiableSumma.lean#L61-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellExponentialChartStrictDifferentiableSumma.lean#L61-L75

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

theorem GlobalTheory.CellDens.Deriv.dg_contOn (k r : ℕ) (j : Fin (2 * r + k + 1)) :
    ContinuousOn (fun x : Fin r → ℂ => dg k r (fun a => 1 + x a) j) (Metric.ball 0 1) := by sorry
