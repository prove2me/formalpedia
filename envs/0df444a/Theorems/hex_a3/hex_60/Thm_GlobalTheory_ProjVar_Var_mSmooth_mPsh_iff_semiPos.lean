-- Prove2me | Theorems.hex_a3.hex_60.Thm_GlobalTheory_ProjVar_Var_mSmooth_mPsh_iff_semiPos
-- name    : GlobalTheory.ProjVar.Var.mSmooth.mPsh_iff_semiPos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:27:01.606152+00:00
-- url     : https://prove2.me/theorems/a3608b5a-9d71-5f89-89cc-63ad8fe4d1e6
-- title:
--   m Smooth: m Psh iff semi Pos
-- statement:
--   The m Smooth construction uses the m Psh iff semi Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralMulFderivOfTsupport.lean#L172-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralMulFderivOfTsupport.lean#L172-L180

import Mathlib
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictPosOfExists
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
import Theorems.hex_98.hex_c4.Thm_GlobalTheory_Weight_IsSmooth_addFn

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
variable {L : LB Y.X} {r : L.ι → Y.Fnˣ}

theorem GlobalTheory.ProjVar.Var.mSmooth.mPsh_iff_semiPos (h : mSmooth Y σ Δ m) (hψ : (Y.an σ).SmoothOn univ ψ)
    (hp : Presents Δ L r) :
    mPsh Y σ Δ m ψ ↔ ((m.toWeight h.posSet_eq hp).addFn ψ).SemiPos (Y.an σ) := by sorry
