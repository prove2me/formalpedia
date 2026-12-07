-- Prove2me | Theorems.hex_a2.hex_ca.Thm_GlobalTheory_ProjVar_Var_mSmooth_mPsh_iff_levi
-- name    : GlobalTheory.ProjVar.Var.mSmooth.mPsh_iff_levi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:27:05.285569+00:00
-- url     : https://prove2.me/theorems/a2ca33c4-004d-5d3f-bd2e-077a70856d21
-- title:
--   m Smooth: m Psh iff levi
-- statement:
--   The m Smooth construction uses the m Psh iff levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralMulFderivOfTsupport.lean#L147-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralMulFderivOfTsupport.lean#L147-L158

import Mathlib
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictPosOfExists
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped ContDiff
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ} {Δ : Y.Dv} {m : Met Y σ Δ} {ψ : Y.pts σ → ℝ}

theorem GlobalTheory.ProjVar.Var.mSmooth.mPsh_iff_levi (h : mSmooth Y σ Δ m) (hψ : (Y.an σ).SmoothOn univ ψ) :
    mPsh Y σ Δ m ψ ↔ ∀ (c : AlgChart Y.str σ Y.dim) (g : Y.Fnˣ) (y : Y.pts σ), y ∈ c.e.source →
      y ∈ eqnSet σ Δ g → ∀ ξ, 0 ≤ c.levi (fun z => m.wt g z + ψ z) y ξ := by sorry
