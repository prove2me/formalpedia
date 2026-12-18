-- Prove2me | Theorems.hex_b0.hex_6c.Thm_FrictionAuction_minimal_demand_base
-- name    : FrictionAuction.minimal_demand_base
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:04.058826+00:00
-- url     : https://prove2.me/theorems/b06cd070-80af-54d6-9dfe-7f78ed8f6a3d
-- title:
--   Minimal demand as an integral submodular base
-- statement:
--   At a nonnegative price vector $p$, buyer $i$'s componentwise minimal demanded bundles form the integral base polyhedron of their rank function,
--   $$\check D_i(p)=B(\check\rho_i(\cdot;p)).$$
--   The rank is submodular on sets of goods.
--
--   This representation describes minimal demand by a fixed total quantity and upper bounds on purchases from each subset.
-- source:
--   Oki and Sato, arXiv:2604.10563v3, Section 2.2, p. 6, equation (1) and the base representation immediately following it, https://arxiv.org/pdf/2604.10563v3

import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market
open FrictionAuction Finset

theorem FrictionAuction.minimal_demand_base {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : 0 ≤ p) (i : N) :
    minDemand mk i p = basePoly (fun S => rankMin mk i S p) ∧
    ∀ A B : Finset M, rankMin mk i (A ∪ B) p + rankMin mk i (A ∩ B) p ≤
      rankMin mk i A p + rankMin mk i B p := by sorry
