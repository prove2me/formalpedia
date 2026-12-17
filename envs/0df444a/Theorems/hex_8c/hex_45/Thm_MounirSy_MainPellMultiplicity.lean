-- Prove2me | Theorems.hex_8c.hex_45.Thm_MounirSy_MainPellMultiplicity
-- name    : MounirSy.MainPellMultiplicity
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:29:37.184127+00:00
-- url     : https://prove2.me/theorems/8c45b6fd-211a-52c5-bf21-eb5829e679c6
-- title:
--   Many distinct multipliers with a large minimum gap in the 392 problem
-- statement:
--   Write $(1+\sqrt 2)^{2i+1}=x_i+y_i\sqrt 2$ and $s_i=(y_i-1)/2$. At $n=s_i$ a witness consists of positive integers $m,u,v$ satisfying
--   $$2n^2<mu^2<2(n+1)^2,\qquad n^2<mv^2<(n+1)^2.$$
--   Its gap is $|u^2-2v^2|$. For every $G,r\in\mathbb N$ there exist $L\ge0$ and $P>0$ such that every $i=L+Pt$, $t\ge0$, has $s_i>14$, at least $r+1$ distinct admissible multipliers $m$, and gap greater than $G$ for every witness.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/003-pell-multiplicity/PellMultiplicity.lean#L1068-L1079

import Definitions.hex_18.hex_7e.Def_MounirSy_PellMultiplicity

open PellMultiplicity

theorem MounirSy.MainPellMultiplicity (G r : ℕ) :
    ∃ L P : ℕ, 0 < P ∧ ∀ t : ℕ,
      14 < s (L+P*t) ∧ Many (L+P*t) (r+1) ∧
        ∀ m u v : ℤ, Witness (s (L+P*t)) m u v → (G:ℤ) < gap u v := by sorry
