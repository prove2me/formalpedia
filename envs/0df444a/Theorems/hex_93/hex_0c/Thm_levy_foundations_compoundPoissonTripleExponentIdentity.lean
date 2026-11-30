-- Prove2me | Theorems.hex_93.hex_0c.Thm_levy_foundations_compoundPoissonTripleExponentIdentity
-- name    : levy_foundations_compoundPoissonTripleExponentIdentity
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-30T21:57:20.490003+00:00
-- url     : https://prove2.me/theorems/930cedf8-a433-42c9-a15e-7f58be286921
-- title:
--   Compound-Poisson triple exponent cancels its small-jump compensator
-- statement:
--   Compound-Poisson triple exponent cancels its small-jump compensator.
-- source:
--   https://github.com/slink/LeanLevy/blob/7e73fd9b23ad52956ec2756a815889a783131ce4/LeanLevy/Processes/CompoundPoissonLaw.lean

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Definitions.hex_bd.hex_e1.Def_levy_foundations_isLevyMeasure
import Definitions.hex_84.hex_12.Def_levy_foundations_levyKhintchineTriple
import Definitions.hex_01.hex_c6.Def_levy_foundations_exponent
import Definitions.hex_f8.hex_78.Def_levy_foundations_isInfinitelyDivisible
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_ef.hex_9e.Def_levy_foundations_compoundPoissonTripleGivenLevyMeasure
open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal

theorem levy_foundations_compoundPoissonTripleExponentIdentity
    (b : ℝ) (r : ℝ≥0) (ν' : Measure ℝ) [IsProbabilityMeasure ν']
    (hlevy : LevyFoundations.isLevyMeasure ((r : ℝ≥0∞) • ν'))
    (ξ : ℝ) :
    LevyFoundations.exponent
      (LevyFoundations.compoundPoissonTripleGivenLevyMeasure b r ν' hlevy) ξ =
      Complex.I * b * ξ + r * (charFun ν' ξ - 1) := by sorry
