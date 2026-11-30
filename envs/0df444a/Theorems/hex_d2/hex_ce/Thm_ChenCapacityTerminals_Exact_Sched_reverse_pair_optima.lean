-- Prove2me | Theorems.hex_d2.hex_ce.Thm_ChenCapacityTerminals_Exact_Sched_reverse_pair_optima
-- name    : ChenCapacityTerminals.Exact.Sched.reverse_pair_optima
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:10.270756+00:00
-- url     : https://prove2.me/theorems/d2ce7a1e-b18f-53ce-b19f-3246642af607
-- title:
--   Reversal: $X$ is a minimum $s$-$t$ side of $G$ iff $V\setminus X$ is a minimum $t$-$s$ side of $G^{\mathrm{rev}}$
-- statement:
--   This is the pair-level form of the orientation argument at the end of Section 4 of the source: "For a global cut, run the rooted algorithm on $G$ and $G^{\mathrm{rev}}$ with the same arbitrary root. Every directed cut either has its sink side excluding $r$ in the original graph or has its complementary sink side excluding $r$ in the reversal. Reversing the second result back and taking the cheaper candidate gives a global minimum cut."
--
--   Let $G$ be a valid directed network on $V$, let $G^{\mathrm{rev}}$ be its reversal, and let $s,t\in V$. Then:
--   1. for every $X\subseteq V$,
--   $$
--   f_{G^{\mathrm{rev}}}(V\setminus X)=f_G(X);
--   $$
--   2. for every $X\subseteq V$, $X$ is a minimum $s$-$t$ sink side of $G$ if and only if $V\setminus X$ is a minimum $t$-$s$ sink side of $G^{\mathrm{rev}}$.
--
--   In particular the minimum $s$-$t$ cut value of $G$ equals the minimum $t$-$s$ cut value of $G^{\mathrm{rev}}$, and optimal sides transfer by complementation.
--
--   **Formalization Note.** $G^{\mathrm{rev}}$ is the mission's `reverseNetwork G`, and optimality is `OptimalPair`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, after the proof of Theorem 1.1: 'run the rooted algorithm on G and G^rev ... has its complementary sink side excluding r in the reversal. Reversing the second result back ...'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem reverse_pair_optima (G : Network) (hG : G.Valid) (s t : ℕ) (hs : s ∈ G.vertices) (ht : t ∈ G.vertices) :
    -- reversal turns a sink side X into the source side V \ X, with the same value ...
    (∀ X ⊆ G.vertices, cut (reverseNetwork G) (G.vertices \ X) = cut G X) ∧
    -- ... so minimum s-t sinks of G correspond to minimum t-s sinks of the reversal
    (∀ X ⊆ G.vertices, OptimalPair G s t X ↔
      OptimalPair (reverseNetwork G) t s (G.vertices \ X)) := by sorry

end ChenCapacityTerminals.Exact.Sched
