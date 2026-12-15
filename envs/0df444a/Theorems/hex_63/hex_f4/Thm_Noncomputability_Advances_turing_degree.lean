-- Prove2me | Theorems.hex_63.hex_f4.Thm_Noncomputability_Advances_turing_degree
-- name    : Noncomputability.Advances.turing_degree
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:11:35.294799+00:00
-- url     : https://prove2.me/theorems/63f446ea-d8c6-5d93-8ef4-6173a8f1efab
-- title:
--   Uniform estimation of channel capacities has Turing degree $\mathbf{0}'$
-- statement:
--   The input gives the dimensions and exact real rational entries of the unnormalized Choi matrix of a finite-dimensional channel $N$. For $n\ge1$, write $q_n,p_n,c_n$ for the optimized coherent, private and Holevo information per use, in bits, allowing arbitrary joint inputs across all $n$ uses. Their suprema over $n$ define the quantum, private and classical capacities $Q,P,C$. Write $h_\infty$ for the infimum over $n$ of the minimum output entropy per use.
--
--   For every rational $\delta,\varepsilon>0$ and each $F\in\{Q,P,C,h_\infty\}$,
--
--   $$
--   \text{uniform estimation of }F\ \equiv_T\ \text{the halting problem}.
--   $$
--
--   1. A halting oracle gives a rational estimate of $F$ to arbitrary accuracy on every valid input.
--   2. Conversely, access to estimates of $F$ with the single fixed additive error $\varepsilon$ suffices to decide halting. For $Q,P,C$ every query satisfies $c_n-q_n\le\delta$ at all positive lengths.
--
--   The query list in the second direction can be fixed before receiving any answers. The stopping rule succeeds for every legal sequence of answers, including different valid replies to repeated queries.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, Turing degree, lines 164–198.

import Definitions.hex_66.hex_80.Def_NCInterfaces
open Noncomputability Noncomputability.Advances

theorem Noncomputability.Advances.turing_degree (δ ε : ℚ) (hd : 0 < δ) (he : 0 < ε) :
    HaltingApproximates Channel.Q ∧ HaltingApproximates Channel.P ∧
    HaltingApproximates Channel.C ∧ HaltingApproximates Channel.hInf ∧
    EstimatesDecideHalting Channel.Q (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.P (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.C (CloseRates δ) ε ∧
    EstimatesDecideHalting Channel.hInf AllChannels ε := by sorry
