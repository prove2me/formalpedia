-- Prove2me | Theorems.hex_89.hex_4d.Thm_Noba2021_Bridges_actualLevyCutoffExpansion
-- name    : Noba2021.Bridges.actualLevyCutoffExpansion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:37:38.86651+00:00
-- url     : https://prove2.me/theorems/894d8847-f747-5180-abb1-4a554323bdbc
-- title:
--   Uniform first-order bound for the actual two-sided Lévy transition
-- statement:
--   The cutoff distribution is the true characteristic-law convolution. Compare its smooth payoff to the actual law and generator, with uniform errors controlled by quadratic small-jump energy and the finite-cutoff time remainder.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_57.hex_42.Thm_Noba2021_Bridges_levyIncrementCutoffConvolution
import Theorems.hex_f9.hex_8c.Thm_Noba2021_Bridges_convolutionLipschitzFirstMoment
import Theorems.hex_db.hex_c0.Thm_Noba2021_Bridges_centeredIndependentNoiseError
import Theorems.hex_7f.hex_56.Thm_Noba2021_Bridges_smallJumpLawVarianceBound
import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Theorems.hex_ce.hex_ce.Thm_Noba2021_Bridges_largeJumpCutoffFirstMoment
import Theorems.hex_bb.hex_9e.Thm_Noba2021_Bridges_finiteCutoffStepBound
import Theorems.hex_bc.hex_21.Thm_Noba2021_Bridges_finiteCutoffTimeRemainderShape
import Theorems.hex_26.hex_63.Thm_Noba2021_Bridges_cutoffGeneratorErrorForTaylorPayoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.actualLevyCutoffExpansion {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (C₂ C₃ E : ℝ) (h₂ : 0≤C₂) (h₃ : 0≤C₃) (hE : 0≤E)
    (he : ∀ x, |e x|≤E)
    (hTaylor : ∀ x z, |w (x+z)-w x-d x*z|≤C₂*z^2)
    (hTaylor₃ : ∀ x z, |w (x+z)-w x-d x*z-e x/2*z^2|≤C₃*|z|^3)
    (hJump : ∀ x, Integrable (jumpIntegrand w d x) M.ν)
    (η : ℝ) (hη : 0<η) (hη₁ : η≤1) :
    ∃ K : ℝ, 0≤K ∧ ∀ t : ℝ≥0, t≤1 → ∀ x : ℝ,
      |(∫ ω, w (x+M.X t ω) ∂P)-w x-(t:ℝ)*generator M w d e x| ≤
        (t:ℝ)*(5*C₂*(∫ z in {z : ℝ | |z|<η}, z^2 ∂M.ν)+K*Real.sqrt (t:ℝ)) := by sorry
