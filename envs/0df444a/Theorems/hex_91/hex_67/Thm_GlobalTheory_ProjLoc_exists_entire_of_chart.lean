-- Prove2me | Theorems.hex_91.hex_67.Thm_GlobalTheory_ProjLoc_exists_entire_of_chart
-- name    : GlobalTheory.ProjLoc.exists_entire_of_chart
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:28:44.275416+00:00
-- url     : https://prove2.me/theorems/9167cfc1-7f20-5121-a2ce-3e7ecb79689e
-- title:
--   Proj Loc: exists entire of chart
-- statement:
--   The Proj Loc construction uses the exists entire of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveChartHolomorphicRatio.lean#L18-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveChartHolomorphicRatio.lean#L18-L45

import Mathlib
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemRangeAppLEChartIff
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_94.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChange
import Definitions.hex_b3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartHolomorphicRatio
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Points GlobalTheory.CxPts
open scoped LinearAlgebra.Projectivization
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjLoc
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ} {N : ℕ}

theorem GlobalTheory.ProjLoc.exists_entire_of_chart (i : X ⟶ PSpace k N) [IsClosedImmersion i]
    (hp : i ≫ PSpace.str k N = p) (a : Fin (N + 1)) (u : Γ(X, i ⁻¹ᵁ ProjSpace.chart k N a)) :
    ∃ Φ : (Fin (N + 1) → ℂ) → ℂ, Differentiable ℂ Φ ∧ ∀ y ∈ ptsIn p σ (i ⁻¹ᵁ ProjSpace.chart k N a),
      ev p σ _ u y = Φ (fun j => ev p σ _ (ProjSpace.pullRatio i _ a le_rfl j) y) := by sorry
