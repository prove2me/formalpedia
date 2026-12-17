-- Prove2me | Theorems.hex_99.hex_6f.Thm_GlobalTheory_FibTriv_prodPt_basePt
-- name    : GlobalTheory.FibTriv.prodPt_basePt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:21:01.756195+00:00
-- url     : https://prove2.me/theorems/996f7e27-36f3-595c-8340-348d1f200dc8
-- title:
--   Fib Triv: prod Pt base Pt
-- statement:
--   The Fib Triv construction uses the prod Pt base Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableProdPt.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableProdPt.lean#L29-L31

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

theorem GlobalTheory.FibTriv.prodPt_basePt {d : ℕ} (v : V (d + 1)) : prodPt (basePt v) (v (Fin.last d)) = v := by sorry
