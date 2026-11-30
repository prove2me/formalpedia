-- Prove2me | Theorems.hex_bc.hex_7a.Thm_Nikodym_LowerBound_card_points_mul_pow_le
-- name    : Nikodym.LowerBound.card_points_mul_pow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:15.647128+00:00
-- url     : https://prove2.me/theorems/bc7a15bb-bd44-4acd-98ea-fdcd4c7edaf6
-- title:
--   Lower Bound: card points mul pow le
-- statement:
--   Blueprint C01: for every `r ≥ 1`, `N * r ^ k ≤ Δ * (q r + (d q + k)) ^ k`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Points.lean#L90-L108
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Points.lean#L90-L108

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Filter Topology
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (H : AlgebraInterface K d) {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime)
variable [DecidablePred fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)]
include H hI

theorem Nikodym.LowerBound.card_points_mul_pow_le {r : ℕ} (hr : 1 ≤ r) :
    #(univ.filter fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)) * r ^ quotDim I ≤
      degree I * (Fintype.card F * r + (d * Fintype.card F + quotDim I)) ^ quotDim I := by sorry
