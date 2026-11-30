-- Prove2me | Theorems.hex_d3.hex_44.Thm_ContiguousCake597_Approximate_MEM_cake_boundary
-- name    : ContiguousCake597.Approximate.MEM.cake_boundary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:00.605998+00:00
-- url     : https://prove2.me/theorems/d344ec78-2f42-56b1-a7a8-ec7bc2d15c2b
-- title:
--   The owner labeling satisfies the Sperner boundary condition
-- statement:
--   Let $D$ be valid cake data with $n=d+1$ agents (step densities, each of positive total value), and let $M\ge1$. Label a grid point $y$ of the order simplex as follows. Its owner is $\big(\sum_i y_i\big)\bmod(d+1)$, and its label is the smallest index of a piece of maximal value for the owner.
--
--   This labeling satisfies the Sperner boundary condition: an empty piece is never labeled. Densities are positive, so every nonempty piece has positive value for every agent, and an empty piece has value $0$.
-- source:
--   Kawase–Roy–Sanpui, STOC 2027 #597, §2 (PPAD membership of Contiguous-EF, cited); construction after Deng–Qi–Saberi 2012 §3 and Su 1999

import Definitions.hex_10.hex_5e.Def_ContiguousCake597_Approximate_MEMDefs

namespace ContiguousCake597.Approximate.MEM

theorem cake_boundary {d : ℕ} (D : CakeData) (hD : D.Valid) (hd : D.n = d + 1) (M : ℕ) (hM : 1 ≤ M) :
    Boundary M (cakeLab (d := d) D M) := by sorry

end ContiguousCake597.Approximate.MEM
