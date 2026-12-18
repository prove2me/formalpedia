-- Prove2me | Theorems.hex_56.hex_60.Thm_SimpleDynMech_binary_posted
-- name    : SimpleDynMech.binary_posted
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:18:05.537491+00:00
-- url     : https://prove2.me/theorems/5660a56a-edd3-5e07-bbb8-f2c522e9df88
-- title:
--   Binary allocations are implemented by posted prices
-- statement:
--   Suppose an incentive-compatible mechanism satisfies voluntary participation and serves every bid with probability zero or one in every period. Then it is a dynamic posted-price mechanism. In each period there is a price $p_t$ for which the assigned allocation and payment lie in
--   $$\{(0,0),(1,p_t)\},$$
--   and each buyer receives a best option from this menu. This turns the single-step allocation of Theorem 2 into an actual price offer.
-- source:
--   Correa, Cristi and Vargas Koch, https://arxiv.org/pdf/2410.11738v1, proof of Theorem 2, pp. 17–18, implementation of a single-step function.

import Definitions.hex_fc.hex_d2.Def_SimpleDynMech_MenuShapes
open SimpleDynMech Set

theorem SimpleDynMech.binary_posted (m : Market) (M : Mechanism m) (hi : IsIC M) (hp : IsVP M)
    (hr : ∀ t < m.T, ∀ v ∈ Icc (0:ℝ) 1, M.r t v = 0 ∨ M.r t v = 1) :
    IsPostedPriceMech M := by sorry
