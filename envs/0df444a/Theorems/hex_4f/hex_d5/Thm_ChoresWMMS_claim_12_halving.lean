-- Prove2me | Theorems.hex_4f.hex_d5.Thm_ChoresWMMS_claim_12_halving
-- name    : ChoresWMMS.claim_12_halving
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:25:00.164806+00:00
-- url     : https://prove2.me/theorems/4fd581de-7082-54b8-af85-1636a978f1b0
-- title:
--   Claim 12 step: $v_i(A_i\setminus M^4)\le 2v'_i(A_i\cap M)\le 2v'_i(A_i)$
-- statement:
--   This is the displayed inequality in the step $I_3\to I_4$ of the proof of Theorem 1 (Appendix A.1, p. 28), on which Claim 12 rests:
--
--   $$
--   v_i(A_i\setminus M^4)\;\le\;2\,v'_i(A_i\cap M)\;\le\;2\,v'_i(A_i).
--   $$
--
--   Let $I=(N,M,w,v)$ be an instance with positive weights and nonnegative costs, and let $w_1$ be the largest weight. The instance $I_4=(N,M\cup M^4,w,v')$ is obtained by rounding costs down. Each original item $e\in M$ gets the cost $v'_i(e)=w_1/2^{q}$ with $q=\lceil\log_{1/2}(v_i(e)/w_1)\rceil$, and a zero cost stays zero. Each compensating item in $M^4$ costs a power-of-$\tfrac12$ multiple of $w_1$ to the agent it was created for and $0$ to everyone else. For every allocation $A$ of $M\cup M^4$ and every agent $a_i$:
--
--   1. for every original item $e\in M$,
--   $$0\le v'_i(e)\le v_i(e)\le 2\,v'_i(e),$$
--   that is, $\tfrac12 v_i(e)\le v'_i(e)\le v_i(e)$;
--   2. $v_i(A_i\setminus M^4)\le 2\,v'_i(A_i\cap M)$;
--   3. $v'_i(A_i\cap M)\le v'_i(A_i)$.
--
--   Combined with $v'_i(A_i)\le\alpha\,\mathrm{WMMS}_i(I_4)$ and $\mathrm{WMMS}_i(I_4)=\mathrm{WMMS}_i(I_3)$, this yields Claim 12.
--
--   **Formalization Note** $I_4$ is `roundValues I qs` for arbitrary compensation lists `qs`. Its items are `M ⊕ Σ (i,j), Fin (qs i j).length`, so $A_i\cap M$ is `univ.filter fun e => A (Sum.inl e) = i`. The lemma holds for every `qs`, whether or not it is a valid compensation.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, step I3 -> I4, pp. 27-28: '1/2 v_i(e) < v'_i(e) <= v_i(e)' and 'v_i(A_i \ M4) <= 2v'_i(A_i ∩ M) <= 2alpha WMMS_i(I4)' (proof of Claim 12).

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

open Finset

theorem claim_12_halving {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : Instance N M) (hI : I.Valid) (qs : N → N → List ℕ)
    (A : RoundedItems N M qs → N) (i : N) :
    (∀ e : M, 0 ≤ (roundValues I qs).v i (Sum.inl e) ∧
      (roundValues I qs).v i (Sum.inl e) ≤ I.v i e ∧
      I.v i e ≤ 2 * (roundValues I qs).v i (Sum.inl e)) ∧
    I.cost i (univ.filter fun e => A (Sum.inl e) = i) ≤
      2 * ∑ e ∈ univ.filter (fun e => A (Sum.inl e) = i), (roundValues I qs).v i (Sum.inl e) ∧
    ∑ e ∈ univ.filter (fun e => A (Sum.inl e) = i), (roundValues I qs).v i (Sum.inl e) ≤
      (roundValues I qs).cost i (bundle A i) := by sorry

end ChoresWMMS
