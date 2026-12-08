-- Prove2me | Theorems.hex_cc.hex_88.Thm_TCS500_Atlas_TCS7478
-- name    : TCS500.Atlas.TCS7478
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:39.831712+00:00
-- url     : https://prove2.me/theorems/cc88a8c9-ded5-5356-af48-152b921afdd0
-- title:
--   Polynomial-time constant approximation for the General Scheduling Problem (TCS-7478)
-- statement:
--   For the explicitly encoded General Scheduling Problem below, is there a deterministic polynomial-time approximation with a universal constant factor?
--
--   An instance has n jobs, positive integer processing requirements $p_j$ and nonnegative integer release times $r_j$ in binary. Time is divided into unit slots $[t,t+1)$; a job may occupy arbitrary slots at integer $t\ge r_j$, at most one job per slot, until $p_j$ slots have been allocated. Completion time $C_j$ is one plus the last occupied slot. Let $H=\max_j r_j+\sum_j p_j$; schedules are required to finish by H. Each cost function $f_j:\{0,\ldots,H\}\to\mathbb Q_{\ge0}$ is supplied by a list of integer breakpoints and rational values, encoded in binary, constant between consecutive breakpoints and nondecreasing. Minimize $\sum_j f_j(C_j)$. This is an explicit discrete-time, piecewise-constant input variant; each job may be preempted between slots at no cost. Output is a list of intervals assigned to jobs, not an H-slot expansion. Running time and output length must be polynomial in total binary input length N, even if H is exponential in N. The guarantee is $\operatorname{cost}\le c\operatorname{OPT}$ for one absolute finite c, including cost zero when $\operatorname{OPT}=0$.
--
--   Give a complete Lean-checked proof of the stated proposition or its negation, for precisely the specified model. A negative answer must rule out every admissible algorithm under the assumptions in the question. A lower bound that needs an additional complexity hypothesis settles the card only if that hypothesis is also proved. A quasipolynomial running time or polynomial dependence on numeric H is not the requested bound.
-- source:
--   TCS-7478, Polynomial-time constant approximation for the General Scheduling Problem, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7478. Alexander Armbruster; Lars Rohwedder; Andreas Wiese A (2+ε)-approximation algorithm for the general scheduling problem in quasipolynomial time, Abstract; GSP model and processing-time restriction. https://arxiv.org/abs/2511.16536. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Interactive.lean (Atlas500.GroupC.TCS7478).

import Definitions.hex_7b.hex_22.Def_TCS500_C_Algorithms

theorem TCS500.Atlas.TCS7478 :
    Atlas500.GroupC.TCS7478 := by sorry
