-- Prove2me | Theorems.hex_62.hex_2f.Thm_Kyprianou_Ch10_LampertiRepair_measurable_reverse_extension_from_per_start_couplings
-- name    : Kyprianou.Ch10.LampertiRepair.measurable_reverse_extension_from_per_start_couplings
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:01:52.243204+00:00
-- url     : https://prove2.me/theorems/622f188d-0901-5256-9bbe-f9169d28e5b4
-- title:
--   Exact per-start pathwise couplings assemble with the same measurable killing clock
-- statement:
--   Assemble the measurable start fibres and preserve the original projection and genuine full driver law, including a measurable external clock.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.MeasurableSpace.Pi
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.measurable_reverse_extension_from_per_start_couplings
    {D Ω J : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace J]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (R : Levy.PositiveJumpPaths J) (κ : J → Mass) (hκ : Measurable κ)
    (hR : Levy.HasLevyLaw R) (hInd : IndependentKilling R κ)
    (hExp : HasKilledLaplaceExponent R κ T)
    (hE : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (R.law (x : ℝ)) κ T.killing)
    (P : ℝ → Measure D) (hP : ∀ x, IsProbabilityMeasure (P x))
    (V : ℝ → Time → D → ℝ) (K : ℝ → D → Mass) (π : ℝ → D → Ω)
    (hV : ∀ x t, Measurable (V x t)) (hK : ∀ x, Measurable (K x)) (hπ : ∀ x, Measurable (π x))
    (hRaw : ∀ x : ℝ, (P x).map (fun w => (K x w,fun t => V x t w)) =
      (R.law x).map (fun w => (κ w,fun t => R.path t w)))
    (hCadlag : ∀ x, ∀ᵐ w ∂P x,
      (∀ t, ContinuousWithinAt (fun s => V x s w) (Ici t) t) ∧
        ∀ t : Time, 0 < t → ∃ l : ℝ, Tendsto (fun s => V x s w) (𝓝[<] t) (𝓝 l) ∧ l ≤ V x t w)
    (hLift : ∀ x : Time, 0 < x → (P (x : ℝ)).map (π (x : ℝ)) = Y.law x)
    (hCopy : ∀ x : Time, 0 < x → ∀ᵐ w ∂P (x : ℝ), ∀ t : Time,
      Killing.atLifetime (V (x : ℝ))
        (Killing.firstLifetime (Levy.firstStrictNegative (V (x : ℝ))) (K (x : ℝ))) t w =
        lampertiReverse Y (π (x : ℝ) w) t) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ (lift : Ω' → Ω) (X : Levy.PositiveJumpPaths Ω') (ζ : Ω' → Mass),
        Measurable lift ∧ Measurable ζ ∧ Levy.HasLevyLaw X ∧ IndependentKilling X ζ ∧ HasKilledLaplaceExponent X ζ T ∧
        (∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing) ∧
        (∀ x : Time, 0 < x → (X.law (x : ℝ)).map lift = Y.law x) ∧
        ∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ), ∀ t : Time,
          Killing.atLifetime X.path (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t w =
            lampertiReverse Y (lift w) t := by sorry
