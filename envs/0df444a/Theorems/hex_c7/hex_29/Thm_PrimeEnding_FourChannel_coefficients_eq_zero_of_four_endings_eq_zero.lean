-- Prove2me | Theorems.hex_c7.hex_29.Thm_PrimeEnding_FourChannel_coefficients_eq_zero_of_four_endings_eq_zero
-- name    : PrimeEnding.FourChannel.coefficients_eq_zero_of_four_endings_eq_zero
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T12:38:38.853426+00:00
-- url     : https://prove2.me/theorems/c7292517-0d1b-59a7-b60c-1091a165aef8
-- title:
--   Vanishing on four ending channels forces all coefficients to vanish
-- statement:
--   When all four channel residuals at endings $1,3,7,9$ vanish, $v(\kappa)=0$ for every Dirichlet character $\kappa$ modulo 10. The proof uses all four channels jointly, not a claim that one channel alone suffices.
-- source:
--   Local proof package `results/prime-endings-analytic`, source module: FourChannel.lean. The exact declarations and proof terms were preserved in an aggregated source file and compiled locally against Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib

open Complex DirichletCharacter ArithmeticFunction Filter Function Metric Set Topology
open scoped BigOperators Interval ArithmeticFunction
noncomputable section
namespace PrimeEnding.FourChannel
/-- The four power-residue channels attached to arbitrary character coefficients.
The argument is the prime-power residue itself, not the residue of a prime base. -/
def channelResidual (v : DirichletCharacter ℂ 10 → ℂ) (u : (ZMod 10)ˣ) : ℂ :=
  -(1 / 4) * ∑ χ, χ (u : ZMod 10)⁻¹ * v χ
end PrimeEnding.FourChannel

namespace PrimeEnding.FourChannel
/-- The four allowed last-digit residues, as units modulo 10. -/
def endingOne : (ZMod 10)ˣ := ZMod.unitOfCoprime 1 (by norm_num)
end PrimeEnding.FourChannel

namespace PrimeEnding.FourChannel
def endingThree : (ZMod 10)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
end PrimeEnding.FourChannel

namespace PrimeEnding.FourChannel
def endingSeven : (ZMod 10)ˣ := ZMod.unitOfCoprime 7 (by norm_num)
end PrimeEnding.FourChannel

namespace PrimeEnding.FourChannel
def endingNine : (ZMod 10)ˣ := ZMod.unitOfCoprime 9 (by norm_num)
end PrimeEnding.FourChannel

open PrimeEnding.FourChannel


theorem PrimeEnding.FourChannel.coefficients_eq_zero_of_four_endings_eq_zero
    (v : DirichletCharacter ℂ 10 → ℂ)
    (h1 : channelResidual v endingOne = 0)
    (h3 : channelResidual v endingThree = 0)
    (h7 : channelResidual v endingSeven = 0)
    (h9 : channelResidual v endingNine = 0) (κ : DirichletCharacter ℂ 10) : v κ = 0 := by sorry
