-- Prove2me | Theorems.hex_4a.hex_f7.Thm_GlobalTheory_GoodTop_chernTop_eq_mixTop
-- name    : GlobalTheory.GoodTop.chernTop_eq_mixTop
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:33:17.270695+00:00
-- url     : https://prove2.me/theorems/4af78090-8907-582c-b50c-b91881b25226
-- title:
--   Good Top: chern Top eq mix Top
-- statement:
--   The Good Top construction uses the chern Top eq mix Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTopDensityEqPolarisedTopChern.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTopDensityEqPolarisedTopChern.lean#L13-L16

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_18.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeFormCoeffChernPolyEqPolarisedStatement
import Definitions.hex_41.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopDensityEqPolarisedTopChern
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.chernTop_eq_mixTop {n m : ℕ} (G : V n → Mat (fun _ : Unit => m) ℂ) (v : V n) :
    chernTop (MvPolynomial.X ((), n)) G v =
      (Real.pi ^ n)⁻¹ * (mixTop fun _ => curvAt (fun u => G u ()) v).re := by sorry
