-- Prove2me | Theorems.hex_88.hex_bd.Thm_Nikodym_LowerBound_sum_choose_le_homHilbert
-- name    : Nikodym.LowerBound.sum_choose_le_homHilbert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:16:42.123131+00:00
-- url     : https://prove2.me/theorems/88bdf82a-0e65-4837-b5c1-669a699a717b
-- title:
--   Lower Bound: sum choose le hom Hilbert
-- statement:
--   Node A04′/A08: **the lower bound from the free submodule.** In the shared setting with
--   `s = k + 1`, if `r : Fin Δ → R` are `S`-linearly independent homogeneous elements of degrees `e`,
--   then `∑_{i : e i ≤ t} (t - e i + k).choose k ≤ homHilbert J t`: the `K`-linear map
--   `⨁_{i : e i ≤ t} S_{t - e i} → R_t`, `(p i) ↦ ∑ i, p i • r i`, is injective.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L368-L418
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L368-L418

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
set_option synthInstance.maxHeartbeats 200000

theorem Nikodym.LowerBound.sum_choose_le_homHilbert (hy : ∀ i, (y i).IsHomogeneous 1)
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    {Δ : ℕ} {r : Fin Δ → MvPolynomial (Fin n) K ⧸ J} {e : Fin Δ → ℕ}
    (hr : ∀ i, IsHomogeneousElem J (r i) (e i)) (hli : LinearIndependent (MvPolynomial (Fin s) K) r)
    {k : ℕ} (hs : s = k + 1) (t : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ e i ≤ t), (t - e i + k).choose k ≤ homHilbert J t := by sorry
