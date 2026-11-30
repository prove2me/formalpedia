-- Prove2me | Theorems.hex_bc.hex_06.Thm_P2M_Nikodym_LowerBound_map_mk__eq_map_factor_478a15b2839a
-- name    : P2M_Nikodym_LowerBound_map_mk__eq_map_factor_478a15b2839a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:18:31.342462+00:00
-- url     : https://prove2.me/theorems/bc06eec1-ecd7-5549-8877-04cf340cd7a9
-- title:
--   P2 M Nikodym Lower Bound map mk  eq map factor 478a15b2839a: P2 M Nikodym Lower Bound map mk  eq map factor 478a15b2839a
-- statement:
--   Blueprint B01: the image of `P_t` in `P ⧸ B` is the image of the image in `P ⧸ A` under the
--   factor map, for `A ≤ B`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L105-L110
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L105-L110

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}

theorem P2M_Nikodym_LowerBound_map_mk__eq_map_factor_478a15b2839a {A B : Ideal (MvPolynomial σ K)} (h : A ≤ B) (t : ℕ) :
    (homogeneousSubmodule σ K t).map (Ideal.Quotient.mkₐ K B).toLinearMap =
      ((homogeneousSubmodule σ K t).map (Ideal.Quotient.mkₐ K A).toLinearMap).map
        (Ideal.Quotient.factorₐ K h).toLinearMap := by sorry

alias «Nikodym».«LowerBound».«map_mkₐ_eq_map_factor» := P2M_Nikodym_LowerBound_map_mk__eq_map_factor_478a15b2839a
