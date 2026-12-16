-- Prove2me | Theorems.hex_94.hex_eb.Thm_Prove2MeOrientedGPSpectrum_singleton_iff_max_degree_one
-- name    : Prove2MeOrientedGPSpectrum.singleton_iff_max_degree_one
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:05.421163+00:00
-- url     : https://prove2.me/theorems/94eb76ce-e63b-5aaf-936c-72671ad2e43c
-- title:
--   Orientation-independent general position exactly at maximum degree at most one
-- statement:
--   In any finite simple graph, all orientations have equal directed general-position number if and only if each vertex has at most one neighbor. [Original source](https://arxiv.org/html/2604.15909v1#S4.SS1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/oriented-general-position-spectrum-nonconstancy/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/oriented-general-position-spectrum-nonconstancy/AUDIT.md)
-- source:
--   Chandran–Di Stefano–Erskine–Haritha–Thomas–Tuite, Conjecture 4.3, https://arxiv.org/html/2604.15909v1#S4.SS1

import Definitions.hex_9d.hex_a7.Def_Prove2MeOrientedGPSpectrum

open Prove2MeOrientedGPSpectrum

open scoped BigOperators

theorem Prove2MeOrientedGPSpectrum.singleton_iff_max_degree_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∀ E F : V → V → Prop, Orientation G E → Orientation G F → gp E=gp F) ↔
    ∀ v u w : V, G.Adj v u → G.Adj v w → u=w := by sorry
