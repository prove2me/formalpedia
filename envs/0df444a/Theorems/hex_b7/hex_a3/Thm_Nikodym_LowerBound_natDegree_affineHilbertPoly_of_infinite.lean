-- Prove2me | Theorems.hex_b7.hex_a3.Thm_Nikodym_LowerBound_natDegree_affineHilbertPoly_of_infinite
-- name    : Nikodym.LowerBound.natDegree_affineHilbertPoly_of_infinite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:17:55.369036+00:00
-- url     : https://prove2.me/theorems/b7a3c527-f25a-5418-a5b1-6517dd938b49
-- title:
--   Lower Bound: nat Degree affine Hilbert Poly of infinite
-- statement:
--   Blueprint A04′ over an infinite field: `natDegree (affineHilbertPoly I) = quotDim I` for a
--   prime `I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Assembly.lean#L54-L58
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Assembly.lean#L54-L58

import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Definitions.hex_7a.hex_93.Def_Nikodym_LowerBound_Algebra_Degree
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}
variable [Infinite K]

theorem Nikodym.LowerBound.natDegree_affineHilbertPoly_of_infinite (I : Ideal (MvPolynomial (Fin d) K))
    [I.IsPrime] : (affineHilbertPoly I).natDegree = quotDim I := by sorry
