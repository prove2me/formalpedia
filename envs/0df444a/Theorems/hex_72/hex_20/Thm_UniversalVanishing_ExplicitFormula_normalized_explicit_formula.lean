-- Prove2me | Theorems.hex_72.hex_20.Thm_UniversalVanishing_ExplicitFormula_normalized_explicit_formula
-- name    : UniversalVanishing.ExplicitFormula.normalized_explicit_formula
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T01:07:16.812822+00:00
-- url     : https://prove2.me/theorems/72203873-b29a-53d5-8f3f-52202efaee34
-- title:
--   Normalized explicit formula for the selected zero series
-- statement:
--   For every real $x>1$, this is the endpoint-normalized identity $$\psi_0(x)=x+\mathrm{zeroSeries}(x)-\log(2\pi)-\frac12\log(1-x^{-2}).$$ The function $\psi_0(x)$ is `normalizedPsi`, which subtracts half the von Mangoldt term at prime-power jumps. The selected zero series is obtained from E4 and retains analytic multiplicities and exact signs.
-- source:
--   Supplied UniversalVanishing development, UniversalVanishing/ExplicitConsequences.lean, declaration `normalized_explicit_formula`; uses accepted E4 target 540252a9-d2c3-5d2e-b772-3cce9ebc7b6c.

import Mathlib
import Definitions.hex_ef.hex_b3.Def_UniversalVanishing_ExplicitConsequences_Defs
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
# Accessors for the analytic explicit formula and tail input

These declarations do not independently establish E4 or E5. Their dependency
reports make that dependence visible.
-/

open Complex Filter Set ArithmeticFunction
open scoped Topology Nat.Prime Chebyshev

theorem UniversalVanishing.ExplicitFormula.normalized_explicit_formula {x : ℝ} (hx : 1 < x) :
    (normalizedPsi x : ℂ) = (x : ℂ) + zeroSeries x -
      (Real.log (2 * Real.pi) : ℂ) -
      (1 / 2 : ℂ) * (Real.log (1 - x ^ (-2 : ℝ)) : ℂ) := by sorry
