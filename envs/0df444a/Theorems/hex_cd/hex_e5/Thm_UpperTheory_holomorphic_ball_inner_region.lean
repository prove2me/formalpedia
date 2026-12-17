-- Prove2me | Theorems.hex_cd.hex_e5.Thm_UpperTheory_holomorphic_ball_inner_region
-- name    : UpperTheory.holomorphic_ball_inner_region
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:22.007003+00:00
-- url     : https://prove2.me/theorems/cde5c18d-50c8-5482-b617-dbdac30ad7de
-- title:
--   Upper Theory: holomorphic ball inner region
-- statement:
--   The Upper Theory construction uses the holomorphic ball inner region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HolomorphicBallInnerRegion.lean#L7-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/HolomorphicBallInnerRegion.lean#L7-L95

import Mathlib
import Definitions.hex_c9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegLogCoordLeRadius
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicArithmetic_DivisorFrames_HolomorphicBallInnerRegion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder

theorem UpperTheory.holomorphic_ball_inner_region :
    ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ) (e : ℕ) (B : Set (Fin e → ℂ)) (y : (Fin e → ℂ) → CxPts (genStr s.T.Z) σ), IsOpen B → 0 ∈ B → IsHolTo B (fun z => (y z).1) → ContinuousOn y B → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ z in 𝓝 (0 : Fin e → ℂ), Inner (y z) → Metric.ball z (c * Real.exp (-(x.r σ (y z)) / 2)) ⊆ {w | Inner (y w)} := by sorry
