-- Prove2me | Theorems.hex_62.hex_47.Thm_GlobalTheory_FibTriv_basePt_apply
-- name    : GlobalTheory.FibTriv.basePt_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:16:13.971693+00:00
-- url     : https://prove2.me/theorems/6247872c-b6e6-51a8-aeb1-beae3db453df
-- title:
--   Fib Triv: base Pt apply
-- statement:
--   The Fib Triv construction uses the base Pt apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableProdPt.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableProdPt.lean#L24-L24

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableProdPt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.LineForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.FibTriv

theorem GlobalTheory.FibTriv.basePt_apply {d : ℕ} (v : V (d + 1)) (a : Fin d) : basePt v a = v a.castSucc := by sorry

attribute [defeq] GlobalTheory.FibTriv.basePt_apply
