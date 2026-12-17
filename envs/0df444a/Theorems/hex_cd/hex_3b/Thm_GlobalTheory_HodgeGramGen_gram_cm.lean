-- Prove2me | Theorems.hex_cd.hex_3b.Thm_GlobalTheory_HodgeGramGen_gram_cm
-- name    : GlobalTheory.HodgeGramGen.gram_cm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:12:38.398121+00:00
-- url     : https://prove2.me/theorems/cd3b5c99-ceb8-5715-aaad-b744dc24e11d
-- title:
--   Hodge Gram Gen: gram cm
-- statement:
--   The Hodge Gram Gen construction uses the gram cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricGramHolomorphicFrameForm.lean#L129-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricGramHolomorphicFrameForm.lean#L129-L137

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Definitions.hex_84.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfConjEqOne
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Definitions.hex_fb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricGramHolomorphicFrameForm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.HodgeGramGen.gram_cm {j : ℕ} {W W₁ P : Matrix (Fin j) (Fin j) ℂ} (hW₁ : IsUnit W₁.det) (h : W₁ᴴ * P⁻¹ * W₁ = 1) :
    ((W₁⁻¹ * W)ᴴ * (W₁⁻¹ * W))ᵀ = Wᵀ * (Pᵀ)⁻¹ * (Wᵀ)ᴴ := by sorry
