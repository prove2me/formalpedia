-- Prove2me | Theorems.hex_79.hex_d0.Thm_P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_comap_subtype_a1a2de4e6341
-- name    : P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_comap_subtype_a1a2de4e6341
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:33:44.500731+00:00
-- url     : https://prove2.me/theorems/79d047b7-22f5-52fa-9d09-fbeaaf11e4ef
-- title:
--   P2 M Nikodym Lower Bound finrank map mk  add finrank comap subtype a1a2de4e6341: P2 M Nikodym Lower Bound finrank map mk  add finrank comap subtype a1a2de4e6341
-- statement:
--   Blueprint A05/B01 (rank–nullity): for a finite-dimensional `K`-subspace `V` of a `K`-algebra
--   `A` and an ideal `J`, `dim (image of V in A ⧸ J) + dim (V ∩ J) = dim V`, with `V ∩ J` written as
--   a subspace of `V`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L60-L67
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L60-L67

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable {A : Type*} [CommRing A] [Algebra K A]

theorem P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_comap_subtype_a1a2de4e6341 (J : Ideal A) (V : Submodule K A)
    [Module.Finite K V] :
    finrank K (V.map (Ideal.Quotient.mkₐ K J).toLinearMap) +
      finrank K ((J.restrictScalars K).comap V.subtype) = finrank K V := by sorry

alias «Nikodym».«LowerBound».«finrank_map_mkₐ_add_finrank_comap_subtype» := P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_comap_subtype_a1a2de4e6341
