-- Prove2me | Theorems.hex_90.hex_7f.Thm_Noncomputability_Advances_threshold_degree
-- name    : Noncomputability.Advances.threshold_degree
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:12:32.94675+00:00
-- url     : https://prove2.me/theorems/907f6726-f1bf-5796-b0b8-439d4e91db70
-- title:
--   Turing degree of strict capacity and entropy comparisons
-- statement:
--   The input gives the dimensions and exact real rational entries of the unnormalized Choi matrix of a finite-dimensional channel $N$. For $n\ge1$, write $q_n,p_n,c_n$ for the optimized coherent, private and Holevo information per use, in bits, allowing arbitrary joint inputs across all $n$ uses. Their suprema over $n$ define the quantum, private and classical capacities $Q,P,C$. Write $h_\infty$ for the infimum over $n$ of the minimum output entropy per use.
--
--   Each of the following four strict comparisons, with rational threshold $r$ included in the input, is computably enumerable on valid descriptions and has Turing degree $\mathbf 0'$ there.
--
--   $$
--   r<Q(N),\qquad r<P(N),\qquad r<C(N),\qquad h_\infty(N)<r.
--   $$
--
--   For each comparison there is a computable list of queries associated with a given program. The program fails to halt on input zero exactly when some query has a negative answer. For any prescribed rational $\delta>0$, all capacity queries satisfy $c_n-q_n\le\delta$ at every positive length.
--
--   This gives hardness using strict comparisons alone, with equality counted as a negative answer.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, lines 178–204. The threshold varies with the input.

import Definitions.hex_66.hex_80.Def_NCInterfaces
open Noncomputability Noncomputability.Advances

theorem Noncomputability.Advances.threshold_degree (δ : ℚ) (hd : 0 < δ) :
    CutDegree (fun T r => r < T.Q) (CloseRates δ) ∧
    CutDegree (fun T r => r < T.P) (CloseRates δ) ∧
    CutDegree (fun T r => r < T.C) (CloseRates δ) ∧
    CutDegree (fun T r => T.hInf < r) AllChannels := by sorry
