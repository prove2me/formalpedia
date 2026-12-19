-- Prove2me | Theorems.hex_98.hex_bb.Thm_QuadraticPST_first_layer
-- name    : QuadraticPST.first_layer
-- status  : Proved
-- author  : @frederico.cancado
-- created : 2026-12-19T01:37:22.574061+00:00
-- url     : https://prove2.me/theorems/98bbaf96-c36b-55c0-9aff-4a822b59bfd6
-- title:
--   The size of the first distance layer
-- statement:
--   For a finite simple graph $G$ realizing $tJ_d$ by either kind of partition with singleton endpoints $u,v$, where $d$ is natural and $t$ a positive integer,
--   $$
--   |\{x\in V(G)\mid \operatorname{dist}_G(u,x)=1\}|=t^2d.
--   $$
--   This fixes the first layer even when positive coordinates within each cell can vary.
-- source:
--   Cançado, Coutinho and Jung Spier (2026), Hexagon 2612.02692v1, p. 2, §1.1, first layer following Theorem 1.2. https://github.com/frederico-cancado/quadraticPST/blob/8f0e64b582368ae7b08c6829145a46536c97c645/Paper.lean#L178-L201

import Definitions.hex_a2.hex_06.Def_QuadraticPSTModels
open Matrix Finset Asymptotics Filter Topology
open QuadraticPST
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
variable {d t : ℕ}

theorem QuadraticPST.first_layer {b : Bool} (ht : 0 < t) (h : Realizes G u v d t b) :
    (univ.filter (fun x => G.dist u x = 1)).card = t^2*d := by sorry
