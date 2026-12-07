-- Prove2me | Theorems.hex_87.hex_c8.Thm_Kyprianou_Ch10_Round9_killed_laplace_exponent_at_zero
-- name    : Kyprianou.Ch10.Round9.killed_laplace_exponent_at_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T13:20:51.939589+00:00
-- url     : https://prove2.me/theorems/87c84004-7d55-512b-9073-7fbac9c4b183
-- title:
--   The killed Laplace exponent at zero parameter is the survival law of the killing time
-- statement:
--   Instantiating the killed Laplace exponent identity at zero parameter turns the killed integrand into the indicator of the survival event and the right-hand side into the mechanism at zero, which is minus the killing rate because the compensated jump integrand vanishes at zero. This is the missing step behind the killing-survival clause of the two-way Lamperti certificate certTheorem10_2, and no card on the platform yet states it.
-- source:
--   Kyprianou (2006), Chapter 10; round nine ingredient for the untouched original obligations

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The killed Laplace exponent identity at zero parameter is the survival law of
the killing time.

Instantiating `HasKilledLaplaceExponent` at `theta = 0` turns the killed integrand
into the indicator of the survival event, and the right-hand side into the mechanism
at zero, which is `-(T.killing)` because the compensated jump integrand vanishes at
zero. This is the missing step behind the killing-survival clause of the two-way
Lamperti certificate `certTheorem10_2`: no card on the platform yet states that the
killed Laplace exponent characterises the survival law of the killing time. -/

theorem Kyprianou.Ch10.Round9.killed_laplace_exponent_at_zero :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω) (kill : Ω → Kyprianou.Ch10.Mass)
      (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.HasKilledLaplaceExponent X kill T →
      ∀ (x : ℝ) (t : Kyprianou.Ch10.Time),
        (∫⁻ ω,
          (if (t : Kyprianou.Ch10.Mass) < kill ω then (1 : Kyprianou.Ch10.Mass) else 0)
            ∂ X.law x) =
          ENNReal.ofReal (Real.exp (-((T.killing : ℝ) * (t : ℝ)))) := by
  sorry
