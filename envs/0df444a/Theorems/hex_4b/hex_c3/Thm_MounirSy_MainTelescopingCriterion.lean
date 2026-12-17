-- Prove2me | Theorems.hex_4b.hex_c3.Thm_MounirSy_MainTelescopingCriterion
-- name    : MounirSy.MainTelescopingCriterion
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:29:32.85435+00:00
-- url     : https://prove2.me/theorems/4bc38822-4126-5423-8a41-37a1c2a31092
-- title:
--   A complete endpoint test for finite telescoping certificates
-- statement:
--   The test accepts $F,G:\mathbb N\to\mathbb Q$ at length $N$ when $G(N)=G(0)$ and $F(k)=G(k+1)-G(k)$ for all $0\le k<N$.
--
--   For every natural number $N$ and rational sequence $F$, the Boolean endpoint test admits a certificate exactly when the finite sum vanishes:
--   $$\big(\exists G,\ \mathrm{accept}(N,F,G)=\mathrm{true}\big)\ \Longleftrightarrow\ \sum_{k=0}^{N-1} F(k)=0.$$
--   The empty sum is included.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/009-sum-certificates/SumCertificates.lean#L32-L40

import Definitions.hex_1e.hex_d1.Def_MounirSy_TelescopingCriterion

open Finset SumCertificates

theorem MounirSy.MainTelescopingCriterion (N : ℕ) (F : ℕ → ℚ) :
    (∃ G, accept N F G = true) ↔ (∑ k ∈ range N, F k) = 0 := by sorry
