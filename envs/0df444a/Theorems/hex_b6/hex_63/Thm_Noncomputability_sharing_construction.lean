-- Prove2me | Theorems.hex_b6.hex_63.Thm_Noncomputability_sharing_construction
-- name    : Noncomputability.sharing_construction
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:07:54.751709+00:00
-- url     : https://prove2.me/theorems/b66380b7-9f08-53c2-9b69-26753ba14741
-- title:
--   Uniform transfer from minimum output entropy to three channel capacities
-- statement:
--   Let $N_i$ be a uniformly computable family of channels specified by exact real rational Choi matrices, with $i$ a pair consisting of a program and a stage. Fix rational $\delta>0$. For each $i$ and positive integer $r$, write $T=N_i^{\otimes r}$.
--
--   One can uniformly compute a real rational channel $M=M_{i,r}$ and an integer $a=a_{i,r}\ge0$. There exists $L\ge1$ with $\log_2 d_{\rm out}(T)+1\le\delta L$ such that, for every positive blocklength $n$,
--
--   $$
--   a-h_n(T)\le q_n(M)\le p_n(M)\le c_n(M)
--   \le a-h_n(T)+\frac{h_n(T)+1}{L}.
--   $$
--
--   Here $h_n$ is minimum output entropy per use and $q_n,p_n,c_n$ are the optimal coherent, private and Holevo information per use in bits. For each $i$, the larger dimension $d_{i,r}$ of $M_{i,r}$ satisfies
--
--   $$
--   \log d_{i,r}=O_i(r^2).
--   $$
--
--   Thus the three block rates stay within $\delta$ at every length, even as the repetition count increases.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section II, Proposition 2 and its effective construction, lines 282–533.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability

theorem Noncomputability.sharing_construction : SharingConstruction := by sorry
