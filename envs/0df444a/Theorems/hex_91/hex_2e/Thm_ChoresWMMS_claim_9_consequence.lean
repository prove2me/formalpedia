-- Prove2me | Theorems.hex_91.hex_2e.Thm_ChoresWMMS_claim_9_consequence
-- name    : ChoresWMMS.claim_9_consequence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:17:52.765911+00:00
-- url     : https://prove2.me/theorems/912e25d3-3d47-596b-bd82-17f435ea672a
-- title:
--   Claim 9 consequence: an $\alpha$-WMMS allocation of $I_1$ is $2\alpha$-WMMS in $I$
-- statement:
--   This is the consequence drawn from Claim 9 in the proof of Theorem 1 (Appendix A.1, p. 26): "Consequently, if agent $a_i$ receives a bundle $A_i$ such that $v_i(A_i)\le\alpha\,\mathrm{WMMS}_i(I_1)$ in instance $I_1$, it follows that $v_i(A_i)\le2\alpha\cdot\mathrm{WMMS}_i(I)$ in the original instance $I$."
--
--   Let $I$ be an instance with positive weights and nonnegative costs. Let $I_1$ be obtained by rounding every weight up to the nearest power-of-$\tfrac12$ fraction of the largest weight, with the costs unchanged. For every $\alpha\ge0$:
--
--   1. $I$ and $I_1$ have the same cost functions, so $v_i(S)$ is the same in both instances for every agent $a_i$ and bundle $S$;
--   2. if $v_i(S)\le\alpha\,\mathrm{WMMS}_i(I_1)$, then $v_i(S)\le2\alpha\,\mathrm{WMMS}_i(I)$;
--   3. every $\alpha$-WMMS allocation of $I_1$ is a $2\alpha$-WMMS allocation of $I$.
--
--   **Formalization Note** $I_1$ is `roundWeights I`, which keeps `v` and sets $w'_i=w_{\max}/2^{\lfloor\log_{1/2}(w_i/w_{\max})\rfloor}$. Allocations are maps $A:M\to N$, and `IsApproxWMMS I α A` means $v_i(A_i)\le\alpha\,\mathrm{WMMS}_i(I)$ for all $i$. The proof imports the platform theorem `ChoresWMMS.claim_9`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1 (Proof of Theorem 1), p. 26: 'Consequently, if agent a_i receives a bundle A_i such that v_i(A_i) <= alpha WMMS_i(I1) in instance I1, it follows that v_i(A_i) <= 2alpha WMMS_i(I) in the original instance I.'

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

open Finset

theorem claim_9_consequence {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (α : ℝ) (hα : 0 ≤ α) :
    (∀ (i : N) (S : Finset M), (roundWeights I).cost i S = I.cost i S) ∧
    (∀ (i : N) (S : Finset M), (roundWeights I).cost i S ≤ α * WMMS (roundWeights I) i →
      I.cost i S ≤ 2 * α * WMMS I i) ∧
    (∀ A : M → N, IsApproxWMMS (roundWeights I) α A → IsApproxWMMS I (2 * α) A) := by sorry

end ChoresWMMS
