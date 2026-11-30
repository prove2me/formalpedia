-- Prove2me | Theorems.hex_8e.hex_f5.Thm_GlobalTheory_TsumCpowHol_rpow_le_rpow_add_rpow
-- name    : GlobalTheory.TsumCpowHol.rpow_le_rpow_add_rpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:55:52.692569+00:00
-- url     : https://prove2.me/theorems/8ef51af6-9d31-4199-a6a8-b2f2c4b3a824
-- title:
--   Tsum Cpow Hol: rpow le rpow add rpow
-- statement:
--   The Tsum Cpow Hol construction uses the rpow le rpow add rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DirichletSeriesIntegralHolomorphic.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DirichletSeriesIntegralHolomorphic.lean#L16-L24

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

theorem GlobalTheory.TsumCpowHol.rpow_le_rpow_add_rpow (c lo hi σ : ℝ) (hc : 0 < c) (h1 : lo ≤ σ) (h2 : σ ≤ hi) :
    c ^ σ ≤ c ^ lo + c ^ hi := by sorry
