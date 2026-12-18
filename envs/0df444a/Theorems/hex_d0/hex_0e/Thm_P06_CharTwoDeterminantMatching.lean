-- Prove2me | Theorems.hex_d0.hex_0e.Thm_P06_CharTwoDeterminantMatching
-- name    : P06_CharTwoDeterminantMatching
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T09:14:25.797913+00:00
-- url     : https://prove2.me/theorems/d00e2ccd-5392-5df1-b0f6-f63c3dc67ad7
-- title:
--   A symmetric determinant in characteristic two is a sum over matchings
-- statement:
--   Let M be a symmetric square matrix indexed by a finite type over a commutative ring in which x+x=0 for every element x. Then its ordinary determinant is the sum, over all finite matchings of the index set, of the product of M(i,mate(i)) over all indices, with unmatched indices fixed. Equivalently, a matching contributes a diagonal entry for each unmatched vertex and a squared off-diagonal entry for each matched edge. The theorem is valid for polynomial coefficient rings of characteristic two as well as fields. It does not by itself prove a compact circuit-size bound or the separate affine-norm repair theorem.
-- source:
--   P06 research archive, affine-norm determinant component; standard matching expansion, no originality claim.

import Definitions.hex_9f.hex_0a.Def_P06_CharTwoMatchingModel

theorem P06_CharTwoDeterminantMatching {α R : Type} [Fintype α] [DecidableEq α]
    [Fintype (P06CharTwoMatching.InvolutivePerm α)]
    [Fintype (P06CharTwoMatching.FiniteMatching α)] [CommRing R]
    (hchar : ∀ x : R, x + x = 0) (M : Matrix α α R)
    (hsym : ∀ i j, M i j = M j i) :
    M.det = ∑ m : P06CharTwoMatching.FiniteMatching α,
      ∏ i, M i (P06CharTwoMatching.matchingPerm m i) := by sorry
