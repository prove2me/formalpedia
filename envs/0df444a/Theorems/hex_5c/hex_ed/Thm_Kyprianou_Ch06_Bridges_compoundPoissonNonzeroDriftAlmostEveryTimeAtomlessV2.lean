-- Prove2me | Theorems.hex_5c.hex_ed.Thm_Kyprianou_Ch06_Bridges_compoundPoissonNonzeroDriftAlmostEveryTimeAtomlessV2
-- name    : Kyprianou.Ch06.Bridges.compoundPoissonNonzeroDriftAlmostEveryTimeAtomlessV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:06:15.120276+00:00
-- url     : https://prove2.me/theorems/5ced6831-bc15-5da1-85ec-36a3c4ae7e80
-- title:
--   Fixed-level atomlessness at almost every time for compound Poisson motion with nonzero drift
-- statement:
--   Use the Chapter 5 atom classification, which applies to arbitrary real marks. All possible mark sums lie in the countable image of lists over the countable set of atoms of the mark law. The previously proved nonzero-drift exceptional-level theorem excludes these sums at Lebesgue almost every positive time.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Tactic
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Compound Poisson motion with nonzero drift has no given atom at almost every positive time. -/
theorem Kyprianou.Ch06.Bridges.compoundPoissonNonzeroDriftAlmostEveryTimeAtomlessV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (tau Y : Nat → Omega → Real) (r : NNReal)
    (F : Measure Real) [IsProbabilityMeasure F]
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F P)
    (d x : Real) (hd0 : d ≠ 0) :
    ∀ᵐ t ∂(volume : Measure Real), 0 < t →
      P {w | LevyFoundations.compoundPoisson d tau Y t w = x} = 0 := by
  sorry
