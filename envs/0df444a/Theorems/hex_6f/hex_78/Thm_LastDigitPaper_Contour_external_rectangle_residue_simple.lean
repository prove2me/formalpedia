-- Prove2me | Theorems.hex_6f.hex_78.Thm_LastDigitPaper_Contour_external_rectangle_residue_simple
-- name    : LastDigitPaper.Contour.external_rectangle_residue_simple
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T15:42:04.797672+00:00
-- url     : https://prove2.me/theorems/6f7840df-9192-57d9-8cb6-8c280d2e3b33
-- title:
--   external rectangle residue simple
-- statement:
--   For a nontrivial rectangle, a function analytic away from finitely many interior simple poles, and prescribed punctured-neighborhood residues, prove that the normalized rectangle integral equals the sum of those residues.
-- source:
--   Attached universal-vanishing-3.zip, LastDigitPaper.Contour.external_rectangle_residue_simple; exact Lean declaration migrated with autoImplicit=false.

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs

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
# External analytic inputs

Only results cited rather than proved in the paper are declared here. The examples
under each declaration check its statement against the installed Mathlib theorem;
they are not used to hide the dependency from later `#print axioms` reports.
-/

open Complex DirichletCharacter ArithmeticFunction









open Filter
open scoped Topology


open LastDigitPaper.Contour

theorem LastDigitPaper.Contour.external_rectangle_residue_simple
    (z w : ℂ) (P : Finset ℂ) (f residue : ℂ → ℂ)
    (hzw : z.re < w.re ∧ z.im < w.im)
    (hP : ∀ x ∈ P, x ∈ OpenRectangle z w)
    (hanalytic : ∀ x ∈ ClosedRectangle z w \ (P : Set ℂ), AnalyticAt ℂ f x)
    (hresidue : ∀ x ∈ P, Tendsto (fun y => (y - x) * f y) (𝓝[≠] x) (𝓝 (residue x))) :
    twoPiIInv * rectangleIntegral f z w = ∑ x ∈ P, residue x:= by sorry
