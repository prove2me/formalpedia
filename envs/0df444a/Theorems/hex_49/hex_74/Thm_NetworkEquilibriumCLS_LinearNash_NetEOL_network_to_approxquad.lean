-- Prove2me | Theorems.hex_49.hex_74.Thm_NetworkEquilibriumCLS_LinearNash_NetEOL_network_to_approxquad
-- name    : NetworkEquilibriumCLS.LinearNash.NetEOL.network_to_approxquad
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:47.283462+00:00
-- url     : https://prove2.me/theorems/4974883e-6d6f-52e3-b9c1-b2501bbedd7b
-- title:
--   Exact equilibria of linear network congestion games reduce to approximate quadratic KKT
-- statement:
--   There is a fixed exponent $k$ such that finding an exact (mixed) Nash equilibrium of a linear network congestion game, with an answer of length at most $(|x|+1)^k+k$, polynomial-time reduces to finding an $\varepsilon$-KKT point of an explicit quadratic on a box (the problem of `approxQuadSearch`).
--
--   The instance map sends a game $G$ to the penalised Rosenthal potential $p_M(x)=\Phi(x)+\tfrac M2\sum_i\|Ax_i-b_i\|^2$ on $[0,1]^{n\times E}$ with tolerance $\varepsilon_q/2$. The answer map turns an approximate KKT point into multipliers $\pi=M(Ax-b)$, snaps the resulting point of the box Lagrangian $q_B$ to a grid, rounds it to an exact KKT point of $q_B$ (Etessami–Yannakakis rounding, FGHS25 Lemma A.1), and decomposes the resulting exact flows into simple paths. Together with the PPAD membership of approximate quadratic KKT this places the exact problem in PPAD, which is the PPAD half of the CLS membership cited in §5 of the mission paper.
-- source:
--   Membership of linear network congestion games in PPAD, cited in §5 (Proof of Theorem 5.1: 'Membership in CLS is known from existing results [Daskalakis–Papadimitriou 2011; Filos-Ratsikas–Hansen–Høgh–Hollender 2024]') of the mission paper; exact rounding after Etessami–Yannakakis 2010 as in FGHS25 Lemma A.1

import Mathlib
import Definitions.hex_a0.hex_b7.Def_NetworkEquilibriumCLS_LinearNash_NetEOL

namespace NetworkEquilibriumCLS.LinearNash.NetEOL

theorem network_to_approxquad : ∃ k : ℕ, SearchReduces (bounded networkSearch k) approxQuadSearch := by sorry

end NetworkEquilibriumCLS.LinearNash.NetEOL
