-- Prove2me | Theorems.hex_ba.hex_a8.Thm_Nikodym_LowerBound_aeval_eq_zero_of_mem_sup_pow_idealOfVars
-- name    : Nikodym.LowerBound.aeval_eq_zero_of_mem_sup_pow_idealOfVars
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:17:15.495515+00:00
-- url     : https://prove2.me/theorems/baa85312-1c48-530c-b4c4-f8db07c26266
-- title:
--   Lower Bound: aeval eq zero of mem sup pow ideal Of Vars
-- statement:
--   Blueprint J02 (key step): if `aeval (mk (tangentIdeal I) ∘ y)` is injective for linear forms
--   `y`, and `aeval y G ∈ I ⊔ 𝔪 ^ r` for a polynomial `G` of total degree `< r`, then `G = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L120-L129
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L120-L129

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {s : ℕ} {y : Fin s → MvPolynomial (Fin d) K}

theorem Nikodym.LowerBound.aeval_eq_zero_of_mem_sup_pow_idealOfVars (hy : ∀ i, (y i).IsHomogeneous 1)
    (hinj : Function.Injective
      (aeval (fun i ↦ Ideal.Quotient.mk (tangentIdeal I) (y i)) :
        MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin d) K ⧸ tangentIdeal I))
    {r : ℕ} {G : MvPolynomial (Fin s) K} (hG : G.totalDegree < r)
    (h : aeval y G ∈ I ⊔ idealOfVars (Fin d) K ^ r) : G = 0 := by sorry
