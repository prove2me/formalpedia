-- Prove2me | Theorems.hex_8f.hex_d3.Thm_P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_inf_1e53a91fc8d5
-- name    : P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_inf_1e53a91fc8d5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:51.324907+00:00
-- url     : https://prove2.me/theorems/8fd3c8a4-bdfe-5562-97f6-b7c002ec118e
-- title:
--   P2 M Nikodym Lower Bound finrank map mk  add finrank inf 1e53a91fc8d5: P2 M Nikodym Lower Bound finrank map mk  add finrank inf 1e53a91fc8d5
-- statement:
--   Blueprint A05/B01 (rank–nullity): for a finite-dimensional `K`-subspace `V` of a `K`-algebra
--   `A` and an ideal `J`, `dim (image of V in A ⧸ J) + dim (J ∩ V) = dim V`, with `J ∩ V` a subspace
--   of `A`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L72-L77
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L72-L77

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable {A : Type*} [CommRing A] [Algebra K A]

theorem P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_inf_1e53a91fc8d5 (J : Ideal A) (V : Submodule K A) [Module.Finite K V] :
    finrank K (V.map (Ideal.Quotient.mkₐ K J).toLinearMap) +
      finrank K ↥(J.restrictScalars K ⊓ V) = finrank K V := by sorry

alias «Nikodym».«LowerBound».«finrank_map_mkₐ_add_finrank_inf» := P2M_Nikodym_LowerBound_finrank_map_mk__add_finrank_inf_1e53a91fc8d5
