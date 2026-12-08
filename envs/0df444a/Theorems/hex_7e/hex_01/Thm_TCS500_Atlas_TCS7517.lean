-- Prove2me | Theorems.hex_7e.hex_01.Thm_TCS500_Atlas_TCS7517
-- name    : TCS500.Atlas.TCS7517
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:38.395506+00:00
-- url     : https://prove2.me/theorems/7e01b7de-5ed7-5deb-811c-ee106d605d73
-- title:
--   Lonely runner conjecture (TCS-7517)
-- statement:
--   For every integer $k\ge1$ and all distinct positive integers $v_1,\ldots,v_k$, does there exist a real number $t\ge0$ such that
--
--
--   $$
--   \min_{1\le i\le k}\|tv_i\|_{\mathbb R/\mathbb Z}\ge\frac1{k+1}?
--   $$
--
--   Here $\|x\|_{\mathbb R/\mathbb Z}=\min_{m\in\mathbb Z}|x-m|$ is distance to the nearest integer. Think of k runners of speeds $v_i$ starting with a stationary observer on a circle of circumference one. The formula asks for a time when every moving runner is at least 1/(k+1) away from that observer around the circle. The number of runners and speeds are unrestricted; no time bound is required.
--
--   Prove in Lean that a suitable time exists for every permitted set of speeds. To refute the assertion, give a finite set of distinct positive integer speeds for which at each time some runner is strictly closer than $1/(k+1)$ to an integer.
-- source:
--   TCS-7517, Lonely runner conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7517. Guillem Perarnau; Oriol Serra The Lonely Runner Conjecture turns 60, Version 3, 12 August 2025; introduction, reductions and connections. https://arxiv.org/abs/2409.20160. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Extremal.lean (TCS500.Full.D.lonelyRunner).

import Definitions.hex_1c.hex_7f.Def_TCS500_D_Combinatorics

theorem TCS500.Atlas.TCS7517 :
    TCS500.Full.D.lonelyRunner := by sorry
