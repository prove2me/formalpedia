-- Prove2me | Theorems.hex_7c.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_isDerivAt0_comp_lin
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.isDerivAt0_comp_lin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:55:37.88386+00:00
-- url     : https://prove2.me/theorems/7c699c7f-ecae-5b6e-92d6-8533188ea955
-- title:
--   Exp Lift: is Deriv At0 comp lin
-- statement:
--   The Exp Lift construction uses the is Deriv At0 comp lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLinearLiftOfAdditiveFamily.lean#L270-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLinearLiftOfAdditiveFamily.lean#L270-L298

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLift

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.isDerivAt0_comp_lin {g m : ℕ} {X : Scheme.{0}} (e : (Fin g → ℂ) → (Sp ℂ ⟶ X))
    (he : ∀ (U : X.Opens) (f : Γ(X, U)), ⊤ ≤ e 0 ⁻¹ᵁ U →
      DifferentiableAt ℂ (fun z => valAt' (e z) U f) 0)
    (L : (Fin m → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (w : Fin m → ℂ) (v : Sp (DualNumber ℂ) ⟶ X) :
    IsDerivAt0 (fun z => e (L z)) w v ↔ IsDerivAt0 e (L w) v := by sorry
