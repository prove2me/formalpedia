-- Prove2me | Theorems.hex_d3.hex_58.Thm_Nikodym_LowerBound_card_normalizationGens_le
-- name    : Nikodym.LowerBound.card_normalizationGens_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:42.628599+00:00
-- url     : https://prove2.me/theorems/d3589a91-5785-5475-92b1-e9a15f4fd2e8
-- title:
--   Lower Bound: card normalization Gens le
-- statement:
--   Blueprint B02(ii): `normalizationGens J y r t` has at most `(r + N).choose N * (t + m).choose m`
--   elements when `s ≤ m + 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L95-L108
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L95-L108

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}

theorem Nikodym.LowerBound.card_normalizationGens_le {J : Ideal (MvPolynomial (Fin N) K)} {s : ℕ}
    {y : Fin s → MvPolynomial (Fin N) K} {r t m : ℕ} (hs : s ≤ m + 1) :
    (normalizationGens J y r t).card ≤ (r + N).choose N * (t + m).choose m := by sorry
