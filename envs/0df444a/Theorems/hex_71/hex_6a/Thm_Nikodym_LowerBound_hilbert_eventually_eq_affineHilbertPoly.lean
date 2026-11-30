-- Prove2me | Theorems.hex_71.hex_6a.Thm_Nikodym_LowerBound_hilbert_eventually_eq_affineHilbertPoly
-- name    : Nikodym.LowerBound.hilbert_eventually_eq_affineHilbertPoly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:24:14.102529+00:00
-- url     : https://prove2.me/theorems/716a500a-0d15-53d1-b76c-af6bb19feb4f
-- title:
--   Lower Bound: hilbert eventually eq affine Hilbert Poly
-- statement:
--   Blueprint A03: `affineHilbertPoly I` is the eventual polynomial of the affine Hilbert function
--   of `I`, for every ideal `I ⊆ P_d`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L283-L285
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L283-L285

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
variable {N : ℕ}
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.hilbert_eventually_eq_affineHilbertPoly (I : Ideal (MvPolynomial (Fin d) K)) :
    ∀ᶠ t : ℕ in atTop, (hilbert I t : ℚ) = (affineHilbertPoly I).eval (t : ℚ) := by sorry
