-- Prove2me | Theorems.hex_d1.hex_40.Thm_ChoresWMMS_approx_wmms_transfer
-- name    : ChoresWMMS.approx_wmms_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:01:44.911279+00:00
-- url     : https://prove2.me/theorems/d1406428-8013-518b-9cd0-64ba085c2962
-- title:
--   Transfer: an $\alpha$-WMMS allocation of a dominating extension restricts to an $(\alpha c)$-WMMS allocation
-- statement:
--   The proof of Theorem 1 (Appendix A.1, p. 28) chains Claims 9–12. Each step builds a new instance from the old one, possibly with extra items, and shows that a good allocation of the new instance, with the extra items discarded, is a good allocation of the old one up to a constant factor. This lemma states that transfer step abstractly.
--
--   Let $I=(N,M,w,v)$ and $I'=(N,M',w',v')$ be instances on the same agents, and let $f:M\hookrightarrow M'$ embed the old items into the new ones. Assume
--
--   1. $v_i(e)\le v'_i(f(e))$ for all agents $a_i$ and items $e\in M$ (old items do not become cheaper);
--   2. $v'_i(e')\ge0$ for all $a_i$ and $e'\in M'$;
--   3. $\mathrm{WMMS}_i(I')\le c\cdot\mathrm{WMMS}_i(I)$ for every agent $a_i$.
--
--   If $A'$ is an $\alpha$-WMMS allocation of $I'$ with $\alpha\ge0$, then its restriction $A=A'\circ f$, which gives each old item $e$ to the agent receiving $f(e)$, is an $(\alpha c)$-WMMS allocation of $I$:
--   $$
--   v_i(A_i)\le\alpha c\cdot\mathrm{WMMS}_i(I)\qquad\text{for every agent }a_i.
--   $$
--
--   The weights of $I$ and $I'$ may differ. Their effect enters only through hypothesis 3, which is where Claim 9 ($c=2$, rounding weights) and the WMMS-preservation statements of Claims 10–12 ($c=1$ or $c=2$) are used.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, Claims 9-12 and Proof of Theorem 1, pp. 26-28.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem approx_wmms_transfer {N M M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] [Fintype M'] [DecidableEq M'] (I : Instance N M)
    (I' : Instance N M') (f : M → M') (hf : Function.Injective f)
    (hv : ∀ i e, I.v i e ≤ I'.v i (f e)) (hnn : ∀ i e', 0 ≤ I'.v i e')
    (α c : ℝ) (hα : 0 ≤ α) (hW : ∀ i, WMMS I' i ≤ c * WMMS I i)
    (A' : M' → N) (hA : IsApproxWMMS I' α A') :
    IsApproxWMMS I (α * c) (A' ∘ f) := by sorry

end ChoresWMMS
