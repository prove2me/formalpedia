-- Prove2me | Theorems.hex_8c.hex_28.Thm_Nikodym_LowerBound_homHilbert_add_finrank_comap_subtype
-- name    : Nikodym.LowerBound.homHilbert_add_finrank_comap_subtype
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:14:28.514767+00:00
-- url     : https://prove2.me/theorems/8c28340b-f8f8-5c9b-ad7e-baadaf29dc0f
-- title:
--   Lower Bound: hom Hilbert add finrank comap subtype
-- statement:
--   Blueprint B01 (rank–nullity): `homHilbert J t + dim_K J_t = dim_K P_t`, with `J_t` as a
--   subspace of `P_t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L123-L127
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L123-L127

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable [Finite σ]

theorem Nikodym.LowerBound.homHilbert_add_finrank_comap_subtype (J : Ideal (MvPolynomial σ K)) (t : ℕ) :
    homHilbert J t +
      finrank K ((J.restrictScalars K).comap (homogeneousSubmodule σ K t).subtype) =
      finrank K (homogeneousSubmodule σ K t) := by sorry
