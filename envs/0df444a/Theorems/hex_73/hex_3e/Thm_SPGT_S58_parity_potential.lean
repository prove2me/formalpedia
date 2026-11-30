-- Prove2me | Theorems.hex_73.hex_3e.Thm_SPGT_S58_parity_potential
-- name    : SPGT.S58.parity_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:31:16.227572+00:00
-- url     : https://prove2.me/theorems/733e2000-ad2e-572a-8774-65bbd34219d7
-- title:
--   A $\mathbb{Z}/2$ edge labelling with zero cycle sums is a coboundary
-- statement:
--   Let $J$ be a connected finite graph and let $f$ assign to each ordered pair of adjacent vertices an element $f(u,v)\in\mathbb Z/2$, symmetric in the sense $f(u,v)=f(v,u)$. Suppose that for every cycle $C=c_1c_2\cdots c_k$ of $J$ (with $k\ge3$ distinct vertices, consecutive ones adjacent and $c_k$ adjacent to $c_1$)
--
--   $$\sum_{i=1}^{k} f(c_i,c_{i+1})=0\qquad(c_{k+1}=c_1).$$
--
--   Then there is a function $\mathrm{col}:V(J)\to\mathbb Z/2$ with
--
--   $$\mathrm{col}(u)+\mathrm{col}(v)=f(u,v)\quad\text{for every edge } uv \text{ of } J.$$
--
--   This is the elementary fact that a $\mathbb Z/2$-valued 1-cochain on a graph which vanishes on every cycle is a coboundary. In the strong perfect graph theorem it converts the cycle-parity condition on rung lengths into a 2-colouring of the subdivision $H$, i.e. it shows that $H$ is bipartite.
-- source:
--   Standard cycle-space fact; used in Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), Section 8, p. 99 (paragraph after 8.1)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace SPGT.S58

theorem parity_potential {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : J.Connected)
    (f : W → W → ZMod 2) (hsym : ∀ u v, J.Adj u v → f u v = f v u)
    (hcyc : ∀ c : List W, IsCycleList J c →
      ((c.zip (c.tail ++ c.take 1)).map (fun x => f x.1 x.2)).sum = 0) :
    ∃ col : W → ZMod 2, ∀ u v, J.Adj u v → col u + col v = f u v := by sorry

end SPGT.S58
