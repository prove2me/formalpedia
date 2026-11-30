-- Prove2me | Theorems.hex_a7.hex_ec.Thm_Nikodym_LowerBound_mk_mem_span_normalizationGens
-- name    : Nikodym.LowerBound.mk_mem_span_normalizationGens
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:55:17.7378+00:00
-- url     : https://prove2.me/theorems/a7ec6eb8-bece-52cc-ba44-4fa0b6007d2b
-- title:
--   Lower Bound: mk mem span normalization Gens
-- statement:
--   Blueprint B02(ii): **the classes of `y ^ α * X ^ β` span the graded pieces of `P ⧸ J`.** For
--   `J ≠ ⊤` homogeneous and linear forms `y` with `𝔪 ^ r ≤ J ⊔ (y)`, the class of every form of
--   degree `t` lies in the `K`-span of `normalizationGens J y r t`. By strong induction on `t`: for
--   `t < r` a form is a combination of monomials `X ^ β` with `|β| = t`; for `t ≥ r` it is
--   `G + ∑ i, y i * H i` with `G ∈ J` and forms `H i` of degree `t - 1` (A02.h), and multiplication by
--   `y i` sends the generators of degree `t - 1` to generators of degree `t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L116-L172
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L116-L172

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}

theorem Nikodym.LowerBound.mk_mem_span_normalizationGens {J : Ideal (MvPolynomial (Fin N) K)} (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin N) K)) {s r : ℕ}
    {y : Fin s → MvPolynomial (Fin N) K} (hy : ∀ i, (y i).IsHomogeneous 1)
    (hr : idealOfVars (Fin N) K ^ r ≤ J ⊔ Ideal.span (Set.range y)) (t : ℕ)
    {F : MvPolynomial (Fin N) K} (hF : F.IsHomogeneous t) :
    Ideal.Quotient.mk J F ∈
      Submodule.span K (normalizationGens J y r t : Set (MvPolynomial (Fin N) K ⧸ J)) := by sorry
