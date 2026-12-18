-- Prove2me | Theorems.hex_ce.hex_03.Thm_StationaryBipMatching_online_policy_selection
-- name    : StationaryBipMatching.online_policy_selection
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-17T21:13:27.295487+00:00
-- url     : https://prove2.me/theorems/ce035a7a-cdb2-55e6-9a45-06c6ea3f74ea
-- title:
--   Implementing the policy choice in Theorem 1.1
-- statement:
--   Fix a rational tolerance $0<q<1/10$, a polynomial-time program solving the tightened online LP, and a polynomial-time matching program $B$ that accepts an LP solution and two tolerance parameters. There is a polynomial-time matching program without external parameters that, for each market and oracle, uses an optimal LP solution $x$ and implements the case choice
--   $$
--   \begin{cases}B(x,q,2q),&\text{if the market is VWHC for }(x,q,2q),\\
--   \text{Algorithm 1 using }x,&\text{otherwise.}\end{cases}
--   $$
--   In the first case the induced policy agrees with the parameterized policy. In the second case it is admissible and has the gain of Algorithm 1. This isolates the program construction used to combine the two approximation guarantees.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, §3.2, pp. 11–12, Definition 3.6 and proof of Theorem 1.1; §2.2, p. 6, Algorithm 1. The tolerance pair is specialized to the identity boost for Proposition 3.7.

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open StationaryBipMatching DynStochMatching.Reward

theorem StationaryBipMatching.online_policy_selection  (q : ℚ) (hq : 0 < q) (hq' : q < 1/10)
    (B : Program) (hB : IsPolyTimeMatching B (fun m k => m*k+m+2))
    (solver : Program) (C d : ℕ)
    (hs : ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k), ∃ t n,
      run O solver (C*(m+k+1)^d) (C*(m+k+1)^d) (lpInput M) = some (t,n) ∧
      M.IsTLPonOptimal (decodeLP m k t)) :
    ∃ P : Program, IsPolyTimeMatching P (fun _ _ => 0) ∧
      ∀ (O : ConvexOracle) (m k : ℕ) (M : Market m k), ∃ x : LPSol m k,
        M.IsTLPonOptimal x ∧
        (M.IsVWHC x q (2*q) →
          programPolicy O P [] M = programPolicy O B (lpReals x ++ [(q:ℝ),2*(q:ℝ)]) M) ∧
        (¬ M.IsVWHC x q (2*q) →
          admissible M.toInstance (programPolicy O P [] M) ∧
          M.gain (programPolicy O P [] M) = M.gain (M.alg1Policy x)) := by sorry
