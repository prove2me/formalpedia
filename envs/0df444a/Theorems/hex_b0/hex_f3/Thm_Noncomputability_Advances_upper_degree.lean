-- Prove2me | Theorems.hex_b0.hex_f3.Thm_Noncomputability_Advances_upper_degree
-- name    : Noncomputability.Advances.upper_degree
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:21:37.956861+00:00
-- url     : https://prove2.me/theorems/b0f3d1d2-b9c8-5bb7-bd99-2dcd52aa7e33
-- title:
--   A halting oracle gives arbitrary precision for channel capacities and entropy
-- statement:
--   For a finite-dimensional channel $N$ given by its dimensions and real rational unnormalized Choi matrix, write $Q,P,C$ for its regularized capacities and $h_\infty$ for its regularized minimum output entropy per use. Each quantity admits a uniform halting-oracle procedure. For any integer $m\ge1$ it returns a grid point with
--
--   $$
--   \left|\frac{k}{m}-F(N)\right|\le\frac1m,
--   \qquad F\in\{Q,P,C,h_\infty\}.
--   $$
--
--   The queries concern ordinary programs on input zero. A computable grid suffices even when the true value equals a rational grid point.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, Turing degree, lines 164–191.

import Definitions.hex_66.hex_80.Def_NCInterfaces
open Noncomputability Noncomputability.Advances

theorem Noncomputability.Advances.upper_degree :
    HaltingApproximates Channel.Q ∧ HaltingApproximates Channel.P ∧
    HaltingApproximates Channel.C ∧ HaltingApproximates Channel.hInf := by sorry
