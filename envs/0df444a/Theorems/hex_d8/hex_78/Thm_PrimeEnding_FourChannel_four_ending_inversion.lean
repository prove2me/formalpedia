-- Prove2me | Theorems.hex_d8.hex_78.Thm_PrimeEnding_FourChannel_four_ending_inversion
-- name    : PrimeEnding.FourChannel.four_ending_inversion
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T12:38:38.57405+00:00
-- url     : https://prove2.me/theorems/d878372b-11cc-503e-b6c9-30b4e445e94e
-- title:
--   Explicit four-ending inversion
-- statement:
--   An explicit sum over endings $1,3,7,9$ recovers $-v(\kappa)$ from the four channel residuals. It uses exactly those four residues and no other unit indices.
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


theorem PrimeEnding.FourChannel.four_ending_inversion (v : DirichletCharacter ℂ 10 → ℂ)
    (κ : DirichletCharacter ℂ 10) :
    κ endingOne * channelResidual v endingOne +
      κ endingThree * channelResidual v endingThree +
      κ endingSeven * channelResidual v endingSeven +
      κ endingNine * channelResidual v endingNine = -v κ := by sorry
