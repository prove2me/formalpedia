-- Prove2me | Theorems.hex_4a.hex_6a.Thm_GlobalTheory_SUChartSection_GSSmooth_cdo_q
-- name    : GlobalTheory.SUChartSection.GSSmooth.cdo_q
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:02:36.527189+00:00
-- url     : https://prove2.me/theorems/4a6ade6e-e0f0-4810-b870-1805ffbd8219
-- title:
--   GSSmooth: cdo q
-- statement:
--   The GSSmooth construction uses the cdo q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnGramSchmidtUpperTriangularFactor.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnGramSchmidtUpperTriangularFactor.lean#L75-L81

import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_23.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnGramSchmidtUpperTriangularFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.SUVol GlobalTheory.RiemConst GlobalTheory.SUChartSection
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SUChartSection GlobalTheory.SUChartSection.GSSmooth
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.SUChartSection.GSSmooth.cdo_q (X : Data E r) {x : Frame X.Ψ r} (hx : IsOrth X x) (τ : X.Ψ) (i j : Fin r) :
    ContDiffOn ℝ ∞ (fun w => ((gsU X w τ)ᵀ * PoinPf.Gw X w τ * (gsU X w τ).map (starRingEnd ℂ)) i j)
      {w : V (nd X) | cpt X x w ∈ X.dom} := by sorry
