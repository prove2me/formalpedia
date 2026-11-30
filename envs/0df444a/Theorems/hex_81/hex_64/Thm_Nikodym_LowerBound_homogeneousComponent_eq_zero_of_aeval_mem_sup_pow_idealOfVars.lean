-- Prove2me | Theorems.hex_81.hex_64.Thm_Nikodym_LowerBound_homogeneousComponent_eq_zero_of_aeval_mem_sup_pow_idealOfVars
-- name    : Nikodym.LowerBound.homogeneousComponent_eq_zero_of_aeval_mem_sup_pow_idealOfVars
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:41:17.586122+00:00
-- url     : https://prove2.me/theorems/8164c0f1-c828-5b1e-b9e5-5d8d2e3a7033
-- title:
--   Lower Bound: homogeneous Component eq zero of aeval mem sup pow ideal Of Vars
-- statement:
--   Blueprint J02 (key step): if `aeval (mk (tangentIdeal I) ∘ y)` is injective for linear forms
--   `y`, and `aeval y G ∈ I ⊔ 𝔪 ^ r` for a polynomial `G` of total degree `< r`, then all
--   homogeneous components of `G` of degree `< m` vanish, for every `m`. Induction on `m`: the
--   degree-`m` component `G_m` satisfies `aeval y G_m ∈ I ⊔ 𝔪 ^ (m + 1)`, so `aeval y G_m` lies in
--   the tangent-cone ideal and `G_m = 0` by injectivity.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L70-L116
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L70-L116

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {s : ℕ} {y : Fin s → MvPolynomial (Fin d) K}

theorem Nikodym.LowerBound.homogeneousComponent_eq_zero_of_aeval_mem_sup_pow_idealOfVars
    (hy : ∀ i, (y i).IsHomogeneous 1)
    (hinj : Function.Injective
      (aeval (fun i ↦ Ideal.Quotient.mk (tangentIdeal I) (y i)) :
        MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin d) K ⧸ tangentIdeal I))
    {r : ℕ} {G : MvPolynomial (Fin s) K} (hG : G.totalDegree < r)
    (h : aeval y G ∈ I ⊔ idealOfVars (Fin d) K ^ r) (m : ℕ) :
    ∀ n < m, homogeneousComponent n G = 0 := by sorry
