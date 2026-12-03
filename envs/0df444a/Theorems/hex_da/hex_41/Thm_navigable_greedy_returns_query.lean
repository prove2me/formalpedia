-- Prove2me | Theorems.hex_da.hex_41.Thm_navigable_greedy_returns_query
-- name    : navigable_greedy_returns_query
-- status  : Proved
-- author  : @avi
-- created : 2026-12-02T19:30:34.109499+00:00
-- url     : https://prove2.me/theorems/da41c567-7403-5b5c-96c4-a302b9d7868d
-- title:
--   Greedy search on a navigable graph finds every in-distribution query
-- statement:
--   Let $G$ be a navigable graph on a finite point set $P$ with distance $d$ ($d(p,p)=0$, $d(p,r)>0$ for $p\neq r$). For every start $s \in P$ and every query $q \in P$:
--
--   1. some run of greedy search from $s$ returns $q$; and
--   2. every run of greedy search from $s$ that stops, stops at $q$.
--
--   This is the defining guarantee that makes navigable graphs attractive for nearest-neighbour search: in-distribution queries are always answered exactly, regardless of the start node and tie-breaking.
-- source:
--   Avi & Musco (2026), Almost Navigable Graphs, https://arxiv.org/abs/2607.14564, Section 1.1 (property of navigable graphs)

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

theorem navigable_greedy_returns_query {V : Type*} [Fintype V]
    (d : V → V → ℝ) (hd : IsDistance d) (G : Graph V) (hG : IsNavigable d G) (s q : V) :
    GreedyReturns d G s q q ∧ ∀ t, GreedyReturns d G s q t → t = q := by
  sorry
