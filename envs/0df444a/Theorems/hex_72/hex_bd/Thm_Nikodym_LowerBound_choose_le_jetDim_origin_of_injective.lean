-- Prove2me | Theorems.hex_72.hex_bd.Thm_Nikodym_LowerBound_choose_le_jetDim_origin_of_injective
-- name    : Nikodym.LowerBound.choose_le_jetDim_origin_of_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:17:02.146311+00:00
-- url     : https://prove2.me/theorems/72bd210a-8eb1-540a-84ba-0fe118b627b6
-- title:
--   Lower Bound: choose le jet Dim origin of injective
-- statement:
--   Blueprint J02: if `aeval (mk (tangentIdeal I) ∘ y)` is injective for `s` linear forms `y`,
--   then `(r - 1 + s).choose s ≤ jetDim I 0 r` for `r ≥ 1`: the polynomials of total degree `≤ r - 1`
--   in `s` variables embed `K`-linearly into `Q_{I,0}(r)` via `G ↦ mk (aeval y G)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L140-L162
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/LowerBound.lean#L140-L162

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.choose_le_jetDim_origin_of_injective (I : Ideal (MvPolynomial (Fin d) K)) {s : ℕ}
    {y : Fin s → MvPolynomial (Fin d) K} (hy : ∀ i, (y i).IsHomogeneous 1)
    (hinj : Function.Injective
      (aeval (fun i ↦ Ideal.Quotient.mk (tangentIdeal I) (y i)) :
        MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin d) K ⧸ tangentIdeal I))
    {r : ℕ} (hr : 1 ≤ r) : (r - 1 + s).choose s ≤ jetDim I 0 r := by sorry
