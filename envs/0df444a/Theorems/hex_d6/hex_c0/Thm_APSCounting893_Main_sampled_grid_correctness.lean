-- Prove2me | Theorems.hex_d6.hex_c0.Thm_APSCounting893_Main_sampled_grid_correctness
-- name    : APSCounting893.Main.sampled_grid_correctness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:32:13.430878+00:00
-- url     : https://prove2.me/theorems/d6c0afd2-6265-5e80-b3ee-85c2d09b7d39
-- title:
--   Equation (6.4) — Correctness probability of the actual sampled APS test
-- statement:
--   Let $I$ be a reduced rational circuit for $F$, and let $R_\theta$ be its actual normalized homogeneous resultant. Choose every coordinate of $\theta$ independently and uniformly from $\{1,\ldots,M\}$, where $M>0$ and $M\ge48D_*$. Then
--   $$
--   \Pr_\theta\!\left[
--   (\mathrm{TC}_t\mathrm{TC}_w\mathrm{TC}_\epsilon R_\theta)(0)=0
--   \iff 0\in\overline{F(\mathbb C^n)}^{\mathrm{Zar}}
--   \right]\ge\frac{11}{12}.
--   $$
--   The probability is over the full finite product grid, with every sample retained. In particular, unsuccessful geometric choices are included in the error probability, and their resultants are still the actual polynomials used by the test. A power-of-two grid of size $2^{40(L+1)^2}$ satisfies the required lower bound uniformly in the circuit encoding length $L$.
-- source:
--   Agarwal, Hari, Pandey and Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 6.2, Equations (6.2)–(6.4), printed pp. 24–25, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.sampled_grid_correctness (I : ReducedCircuit) (M : ℕ) (hM : 0 < M)
    (hGrid : 48*sourceDStar I.n I.rawMap.d ≤ M) :
    (Set.ncard {theta : Fin (I.n+I.n+(I.n+1)) → Fin M |
      MvPolynomial.eval (fun _ : Fin 4 => (0 : ℚ))
        (nestedTrailing [0,1,2] (rationalSampledResultant I
          (fun i => ((theta i).val : ℤ)+1))) = 0 ↔ hasAPS I.rawMap.F} : ℝ) /
      (Fintype.card (Fin (I.n+I.n+(I.n+1)) → Fin M) : ℝ) ≥ 11/12 := by sorry
