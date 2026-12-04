-- Prove2me | Theorems.hex_84.hex_88.Thm_OAI_PiExponent_CurveImageAffineCoordinates_coordinates_generic_map
-- name    : OAI.PiExponent.CurveImageAffineCoordinates.coordinates_generic_map
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:55:28.966693+00:00
-- url     : https://prove2.me/theorems/84886f17-fe3d-5c2b-80b9-625edfe889b0
-- title:
--   The generic point in affine coordinates
-- statement:
--   Evaluating the coordinate polynomials in the function field and applying the affine chart map gives the same morphism as the generic point followed by the given embedding.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Geometry/CurveImageAffineCoordinates.lean#L64-L88

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

noncomputable section
namespace PiExponent.CurveImageAffineCoordinates
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {C X : Scheme.{0}} [IsIntegral C]
variable {ι : Type}

theorem coordinates_generic_map
    (p : C ⟶ Spec (.of ℂ)) (U : C.affineOpens) [Nonempty U.1]
    (q : Spec Γ(C,U.1) ⟶ Spec (.of (MvPolynomial ι ℂ)))
    (hq : q ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ)) =
      U.2.fromSpec ≫ p)
    (j : Spec (.of (MvPolynomial ι ℂ)) ⟶ X) (i : C ⟶ X)
    (hchart : q ≫ j = U.2.fromSpec ≫ i) :
    letI := IntegralAffineOpenDimension.functionFieldAlgebra p
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (coordinates U q)).toRingHom) ≫ j =
      C.fromSpecStalk (genericPoint C) ≫ i := by sorry

end PiExponent.CurveImageAffineCoordinates

end

end OAI
