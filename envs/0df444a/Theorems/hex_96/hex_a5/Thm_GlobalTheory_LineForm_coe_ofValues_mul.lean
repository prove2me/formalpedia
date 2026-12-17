-- Prove2me | Theorems.hex_96.hex_a5.Thm_GlobalTheory_LineForm_coe_ofValues_mul
-- name    : GlobalTheory.LineForm.coe_ofValues_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:43:59.897934+00:00
-- url     : https://prove2.me/theorems/96a59a5e-a497-5ecf-b897-fe4160d3768c
-- title:
--   Line Form: coe of Values mul
-- statement:
--   The Line Form construction uses the coe of Values mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOmegaFormSqZero.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOmegaFormSqZero.lean#L11-L17

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_10.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormSqZero
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.LineForm

theorem GlobalTheory.LineForm.coe_ofValues_mul {n : ℕ} (u v : ReciprocityTheory.L2DbarEstimates.V n → ℂ) :
    ((ofValues (fun ξ η => u ξ * v η) : Ev n) : Alt n) =
      ExteriorAlgebra.ι ℂ (∑ a, u (GlobalTheory.GoodMetric.coordVec a) • Pi.single (Sum.inl a) (1 : ℂ) : Fin n ⊕ Fin n → ℂ) *
      ExteriorAlgebra.ι ℂ (∑ b, v (GlobalTheory.GoodMetric.coordVec b) • Pi.single (Sum.inr b) (1 : ℂ) : Fin n ⊕ Fin n → ℂ) := by sorry
