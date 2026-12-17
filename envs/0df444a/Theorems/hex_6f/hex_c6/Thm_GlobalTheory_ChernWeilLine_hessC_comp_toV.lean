-- Prove2me | Theorems.hex_6f.hex_c6.Thm_GlobalTheory_ChernWeilLine_hessC_comp_toV
-- name    : GlobalTheory.ChernWeilLine.hessC_comp_toV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:35:50.118312+00:00
-- url     : https://prove2.me/theorems/6fc69ae5-f77d-5003-88f5-e99c1495df27
-- title:
--   Chern Weil Line: hess C comp to V
-- statement:
--   The Chern Weil Line construction uses the hess C comp to V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialCombinationChart.lean#L85-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialCombinationChart.lean#L85-L103

import Mathlib
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_90.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopPowLinearSumStatement
import Definitions.hex_52.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialCombinationChart
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ChernWeilLine
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Classical
open GlobalTheory GlobalTheory.ChernWeilLine
open GlobalTheory.FinChart

theorem GlobalTheory.ChernWeilLine.hessC_comp_toV {n : ℕ} (h : V n → ℝ) (z : Fin n → ℂ) (hh : ContDiffAt ℝ 2 h (toV n z)) :
    hessC (h ∘ toV n) z = Matrix.of fun a b => GlobalTheory.leviForm h (toV n z) (coordVec a) (coordVec b) := by sorry
