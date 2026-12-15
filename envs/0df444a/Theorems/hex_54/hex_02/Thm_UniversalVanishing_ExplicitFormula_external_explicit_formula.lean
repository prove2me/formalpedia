-- Prove2me | Theorems.hex_54.hex_02.Thm_UniversalVanishing_ExplicitFormula_external_explicit_formula
-- name    : UniversalVanishing.ExplicitFormula.external_explicit_formula
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T16:33:40.266118+00:00
-- url     : https://prove2.me/theorems/540252a9-d2c3-5d2e-b772-3cce9ebc7b6c
-- title:
--   external explicit formula
-- statement:
--   Establish the endpoint-normalized Chebyshev explicit formula with convergence of the finite height-ordered nontrivial-zero windows. This is the analytic input E4, kept as an open target until separately proved.
-- source:
--   Attached universal-vanishing-3.zip, UniversalVanishing.ExplicitFormula.external_explicit_formula; exact Lean declaration migrated with autoImplicit=false.

import Mathlib
import Definitions.hex_17.hex_3f.Def_UniversalVanishing_ExplicitFormula_Defs
import Definitions.hex_4e.hex_34.Def_UniversalVanishing_ExplicitWindowFinset_Defs

namespace LastDigitPaper
end LastDigitPaper
namespace PrimeEndings
end PrimeEndings
namespace UniversalVanishing
end UniversalVanishing
namespace ZeroCriteria
end ZeroCriteria
namespace analyticOrderAt
end analyticOrderAt
namespace prime_mod30
end prime_mod30
namespace primesSpec
end primesSpec
namespace LastDigitPaper.Contour
end LastDigitPaper.Contour
namespace LastDigitPaper.Moments
end LastDigitPaper.Moments
namespace LastDigitPaper.Series
end LastDigitPaper.Series
namespace LastDigitPaper.Zeta
end LastDigitPaper.Zeta
namespace PrimeEndings.Digits
end PrimeEndings.Digits
namespace PrimeEndings.Wheel30
end PrimeEndings.Wheel30
namespace PrimeEndings.ZetaBridge
end PrimeEndings.ZetaBridge
namespace UniversalVanishing.ContourBounds
end UniversalVanishing.ContourBounds
namespace UniversalVanishing.ExplicitFormula
end UniversalVanishing.ExplicitFormula
namespace UniversalVanishing.Normalization
end UniversalVanishing.Normalization
namespace UniversalVanishing.PrimeConnections
end UniversalVanishing.PrimeConnections
namespace ZeroCriteria.onCriticalLine_of_riemannHypothesis
end ZeroCriteria.onCriticalLine_of_riemannHypothesis
namespace LastDigitPaper.Contour.ClosedRectangle
end LastDigitPaper.Contour.ClosedRectangle
namespace LastDigitPaper.Contour.IsSievePrime
end LastDigitPaper.Contour.IsSievePrime
namespace LastDigitPaper.Contour.OpenRectangle
end LastDigitPaper.Contour.OpenRectangle
namespace LastDigitPaper.Contour.correctionPoint
end LastDigitPaper.Contour.correctionPoint
namespace LastDigitPaper.Contour.twoPiIInv
end LastDigitPaper.Contour.twoPiIInv
namespace LastDigitPaper.Moments.Admissibility
end LastDigitPaper.Moments.Admissibility
namespace LastDigitPaper.Moments.D40Continuation
end LastDigitPaper.Moments.D40Continuation
namespace LastDigitPaper.Moments.auxiliary
end LastDigitPaper.Moments.auxiliary
namespace LastDigitPaper.Moments.auxiliaryCorrectionIndices
end LastDigitPaper.Moments.auxiliaryCorrectionIndices
namespace LastDigitPaper.Moments.factor
end LastDigitPaper.Moments.factor
namespace LastDigitPaper.Moments.finiteD40
end LastDigitPaper.Moments.finiteD40
namespace LastDigitPaper.Moments.principalPoles
end LastDigitPaper.Moments.principalPoles
namespace LastDigitPaper.Moments.residuePoles
end LastDigitPaper.Moments.residuePoles
namespace LastDigitPaper.Series.copLambda
end LastDigitPaper.Series.copLambda
namespace LastDigitPaper.Series.residueD
end LastDigitPaper.Series.residueD
namespace LastDigitPaper.Series.zetaLocal
end LastDigitPaper.Series.zetaLocal
namespace PrimeEndings.Wheel30.survives
end PrimeEndings.Wheel30.survives
namespace UniversalVanishing.ExplicitFormula.normalizedPsi
end UniversalVanishing.ExplicitFormula.normalizedPsi
namespace UniversalVanishing.ExplicitFormula.zeroTerm
end UniversalVanishing.ExplicitFormula.zeroTerm
namespace UniversalVanishing.PrimeConnections.coprimePsi
end UniversalVanishing.PrimeConnections.coprimePsi
namespace UniversalVanishing.PrimeConnections.psiSelect
end UniversalVanishing.PrimeConnections.psiSelect
namespace UniversalVanishing.PrimeConnections.residuePsi
end UniversalVanishing.PrimeConnections.residuePsi
namespace UniversalVanishing.PrimeConnections.truncatedD10
end UniversalVanishing.PrimeConnections.truncatedD10
namespace UniversalVanishing.PrimeConnections.truncatedResidueD
end UniversalVanishing.PrimeConnections.truncatedResidueD
namespace LastDigitPaper.Moments.Admissibility.correctionIndexSet
end LastDigitPaper.Moments.Admissibility.correctionIndexSet
namespace LastDigitPaper.Moments.Admissibility.correctionIndices
end LastDigitPaper.Moments.Admissibility.correctionIndices

/-!
# New external analytic assumptions E4 and E5

E4 and E5 are genuine classical analytic inputs, not logical consequences of
RH. E4 uses the endpoint-normalized ψ₀. E5 is the strong truncated formula
with the published range for the Cully-Hugill–Johnston constant at α=1/2:
M=5.03, x_M=e^40, for x≥x_M and max{51,log x}<T<(√x−2)/2.
-/

open Complex Filter Set ArithmeticFunction
open scoped Topology Nat.Prime Chebyshev


open UniversalVanishing.ExplicitFormula

theorem UniversalVanishing.ExplicitFormula.external_explicit_formula :
  ∃ S : ℝ → ℂ,
    (∀ x : ℝ, 1 < x →
      Tendsto (fun N : ℕ => zeroWindowSum x (N : ℝ)) atTop (𝓝 (S x))) ∧
    (∀ x : ℝ, 1 < x →
      (normalizedPsi x : ℂ) = (x : ℂ) + S x - (Real.log (2 * Real.pi) : ℂ) -
        (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ)):= by sorry
