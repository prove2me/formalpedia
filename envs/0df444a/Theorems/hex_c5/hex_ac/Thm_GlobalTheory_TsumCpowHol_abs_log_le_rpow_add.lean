-- Prove2me | Theorems.hex_c5.hex_ac.Thm_GlobalTheory_TsumCpowHol_abs_log_le_rpow_add
-- name    : GlobalTheory.TsumCpowHol.abs_log_le_rpow_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:48:52.082666+00:00
-- url     : https://prove2.me/theorems/c5acd794-ef47-5201-81f5-57a42e3ab1db
-- title:
--   Tsum Cpow Hol: abs log le rpow add
-- statement:
--   The Tsum Cpow Hol construction uses the abs log le rpow add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DirichletSeriesIntegralHolomorphic.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DirichletSeriesIntegralHolomorphic.lean#L6-L14

import Mathlib
import Definitions.hex_8d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DirichletSeriesIntegralHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric
open GlobalTheory GlobalTheory.TsumCpowHol

theorem GlobalTheory.TsumCpowHol.abs_log_le_rpow_add (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    |Real.log c| ≤ (c ^ δ + c ^ (-δ)) / δ := by sorry
