-- Prove2me | Theorems.hex_91.hex_aa.Thm_Nikodym_LowerBound_leadingCoeff_affineHilbertPoly_of_infinite
-- name    : Nikodym.LowerBound.leadingCoeff_affineHilbertPoly_of_infinite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:19:05.759874+00:00
-- url     : https://prove2.me/theorems/91aa674d-48ef-5f4f-81f8-ff647348e193
-- title:
--   Lower Bound: leading Coeff affine Hilbert Poly of infinite
-- statement:
--   Blueprint A04′ over an infinite field: the leading coefficient of the affine Hilbert
--   polynomial of a prime `I` is `degree I / (quotDim I)!`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Assembly.lean#L62-L67
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Assembly.lean#L62-L67

import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}
variable [Infinite K]

theorem Nikodym.LowerBound.leadingCoeff_affineHilbertPoly_of_infinite (I : Ideal (MvPolynomial (Fin d) K))
    [I.IsPrime] :
    (affineHilbertPoly I).leadingCoeff = (degree I : ℚ) / (quotDim I).factorial := by sorry
