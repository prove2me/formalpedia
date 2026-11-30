-- Prove2me | Theorems.hex_5d.hex_e1.Thm_GRH_balanced_moebius_factorization_with_two_independent_cutoffs
-- name    : GRH.balanced_moebius_factorization_with_two_independent_cutoffs
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T16:46:18.304821+00:00
-- url     : https://prove2.me/theorems/5de1bde1-59d9-44ab-a7c5-6176f58ce8ab
-- title:
--   A two-cutoff Möbius identity in any residue class with both remaining factors large
-- statement:
--   For U≤N, 1≤V≤N and UV≤N the exact sum of μ(n) through N in any residue class equals the two short Möbius prefixes through U and V, minus the short progression counts, plus a sum over U<d≤N/(V+1) and V<m≤N/d. In the long sum rad(m)>V and only the divisors in the least-prime window of m are used.
-- source:
--   Formalized for the assigned centered Möbius progression theorem on Prove2Me. The divisor-pair reindexing is adapted from the accepted centered remainder. https://prove2.me/submissions/d3678297-aaf8-42d1-8177-c9a80f031779 . The classical starting identity is in Helfgott and Thompson, section 2. https://doi.org/10.1007/s40993-022-00408-8 .

import Definitions.hex_4e.hex_4b.Def_GRH_BalancedMoebius
open Finset GRH.BalancedMoebius GRH.OneSidedMoebius GRH.FactorialMoebius

theorem GRH.balanced_moebius_factorization_with_two_independent_cutoffs (q : ℕ) [NeZero q] (a : ZMod q) (N U V : ℕ)
    (hU : U ≤ N) (hV : 1 ≤ V) (hVN : V ≤ N) (hUV : U*V ≤ N) :
    residue a N = residue a U + residue a V - rawShort q a N U V + longSum a N U V := by sorry
