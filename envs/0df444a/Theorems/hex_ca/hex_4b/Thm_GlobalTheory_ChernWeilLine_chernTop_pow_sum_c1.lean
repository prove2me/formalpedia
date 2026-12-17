-- Prove2me | Theorems.hex_ca.hex_4b.Thm_GlobalTheory_ChernWeilLine_chernTop_pow_sum_c1
-- name    : GlobalTheory.ChernWeilLine.chernTop_pow_sum_c1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:43:32.713776+00:00
-- url     : https://prove2.me/theorems/ca4b23a3-9a7d-5539-8b90-4cfef68fdc8a
-- title:
--   Chern Weil Line: chern Top pow sum c1
-- statement:
--   The Chern Weil Line construction uses the chern Top pow sum c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTopPowLinearSum.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTopPowLinearSum.lean#L13-L34

import Mathlib
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_a5.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopPowLinearSum
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernWeilLine

theorem GlobalTheory.ChernWeilLine.chernTop_pow_sum_c1 {n : ℕ} {ι : Type} [Fintype ι] (t : ι → ℝ) (G : V n → Mat (fun _ : ι => 1) ℂ) (v : V n) :
    chernTop ((∑ i, C (t i) * X (i, 1)) ^ n) G v = n.factorial / Real.pi ^ n *
      (∑ i, (t i : ℂ) • Matrix.of fun a b => curv (fun u => G u i) v (coordVec a) (coordVec b) 0 0).det.re := by sorry
