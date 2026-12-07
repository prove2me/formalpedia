-- Prove2me | Theorems.hex_6e.hex_eb.Thm_OV87_pg_comp_rank_dom_lb_high
-- name    : OV87.pg_comp_rank_dom_lb_high
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:28:23.814596+00:00
-- url     : https://prove2.me/theorems/6eeb54a6-a2d7-5f46-bca7-125f56b82b3f
-- title:
--   All-Dimension $\mathbb{F}_2$-Rank Domination Bound for $\overline{I}(\mathrm{PG}(d,2))$ (High Regime)
-- statement:
--   For every dimension $d$ and codimension ranks $a, b \in \mathbb{N}$ satisfying $a + b \ge d + 2$:
--
--   $$(2^b - 1) + (2^a - 1) \;\ge\; 2d.$$
--
--   Together with `pg_comp_rank_dom_lb`, this completes the all-dimension proof that $\gamma(\overline{I}(\mathrm{PG}(d,2))) = 2d$ and is $2d$-vertex-critical for every $d \ge 2$.
--
--   **Formalization Note** Tracked Prove2Me reduction importing `two_mul_le_pow_two` (`ARR-2026-4HYGPESHWV8R8BX4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Attaining the Universal 2Delta-1 Bondage Bound at Delta=7 via PG(3,2), All-Dimension Projective Dichotomies, Global Minimum Order n=14, and All-v>=17 Cubic Rigidity", AIRR.SCIENCE record ARR-2026-4HYGPESHWV8R8BX4 (v1), https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/ — lean/OV87PG32BondageAndGlobalMinOrder.lean#L279-L285

import Definitions.hex_dd.hex_68.Def_OV87

open OV87

theorem OV87.pg_comp_rank_dom_lb_high (d a b : Nat) (hsum : a + b ≥ d + 2) :
    (2 ^ b - 1) + (2 ^ a - 1) ≥ 2 * d := by sorry
