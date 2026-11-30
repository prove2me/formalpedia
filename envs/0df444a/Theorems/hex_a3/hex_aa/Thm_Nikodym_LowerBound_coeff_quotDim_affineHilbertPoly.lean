-- Prove2me | Theorems.hex_a3.hex_aa.Thm_Nikodym_LowerBound_coeff_quotDim_affineHilbertPoly
-- name    : Nikodym.LowerBound.coeff_quotDim_affineHilbertPoly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:02:13.73155+00:00
-- url     : https://prove2.me/theorems/a3aa03d8-1599-583e-9d56-9f4ea3ab1bd8
-- title:
--   Lower Bound: coeff quot Dim affine Hilbert Poly
-- statement:
--   Blueprint B03: the coefficient of `X ^ quotDim I` in the affine Hilbert polynomial of a prime
--   `I` is `degree I / (quotDim I)!` (given the A04′ facts).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ProperCut.lean#L73-L80
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ProperCut.lean#L73-L80

import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Polynomial Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.coeff_quotDim_affineHilbertPoly (hF : DegreeFacts K d)
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime] :
    (affineHilbertPoly I).coeff (quotDim I) = (degree I : ℚ) / (quotDim I).factorial := by sorry
