-- Prove2me | Theorems.hex_cd.hex_e3.Thm_GlobalTheory_HodgeGramGen_an_moeb
-- name    : GlobalTheory.HodgeGramGen.an_moeb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:56:51.673728+00:00
-- url     : https://prove2.me/theorems/cde3a987-8a93-50e3-bfa6-f57aa7045374
-- title:
--   Hodge Gram Gen: an moeb
-- statement:
--   The Hodge Gram Gen construction uses the an moeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricGramHolomorphicFrameForm.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricGramHolomorphicFrameForm.lean#L110-L114

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Definitions.hex_84.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfConjEqOne
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Definitions.hex_fb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricGramHolomorphicFrameForm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.LieBase
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ArcQ GlobalTheory.HodgeSmooth
open ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.FramePairGram Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.PointChern
open GlobalTheory.FlagBundle
open GlobalTheory GlobalTheory.HodgeGramGen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.HodgeGramGen.an_moeb (X : Data E r) {j : ℕ} (hj : j ≤ r) (hp : X.p0 = r - j) (τ : X.Ψ) {x₀ : Frame X.Ψ r}
    (hx : x₀ ∈ X.dom) (a : Fin j) (b : Fin (r - j)) :
    AnalyticAt ℂ (fun x : Frame X.Ψ r => moeb (frameCo X hj x τ) 0 a b) x₀ := by sorry
