-- Prove2me | Theorems.hex_af.hex_9f.Thm_ChoresWMMS_wmms_rescale_invariance
-- name    : ChoresWMMS.wmms_rescale_invariance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:34:18.402484+00:00
-- url     : https://prove2.me/theorems/af9f4759-468a-5834-8205-6a67c496f03a
-- title:
--   Rescaling weights by $1/s$ and costs by $1/V$: $\mathrm{WMMS}'_i=\mathrm{WMMS}_i/V$ and $\alpha$-WMMS bounds transfer (general Claim 11)
-- statement:
--   This is a general form of Claim 11 of Appendix A.1 (p. 27). That step ($I_2\to I_3$) scales every weight by $\sum_l w_l$ and agent $a_i$'s costs by $v_i(M)$, and asserts that $\alpha$-WMMS bounds transfer in both directions. Here the two scale factors are arbitrary positive constants.
--
--   Let $I=(N,M,w,v)$ have positive weights, and let $s>0$ and $V>0$. Let $I'=(N,M,w',v')$ satisfy
--   $$
--   w'_j=\frac{w_j}{s}\quad(j\in N),\qquad v'_i(e)=\frac{v_i(e)}{V}\quad(e\in M)
--   $$
--   for a fixed agent $a_i$. Then
--
--   1. $\mathrm{WMMS}_i(I')=\mathrm{WMMS}_i(I)/V$; and
--   2. for every $\alpha\in\mathbb R$ and every bundle $T\subseteq M$,
--   $$
--   v'_i(T)\le\alpha\,\mathrm{WMMS}_i(I')\iff v_i(T)\le\alpha\,\mathrm{WMMS}_i(I).
--   $$
--
--   So a common rescaling of all weights does not change any WMMS value, and rescaling one agent's costs rescales that agent's WMMS by the same factor. This is why the normalisation $\sum_jw_j=1$, $v_i(M)=1$ of canonical instances (Definition 2) costs nothing.
--
--   **Formalization Note** No condition on $\alpha$ or on the other agents' costs is needed. Taking $s=\sum_lw_l$ and $V=v_i(M)$ recovers the platform's Claim 11.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix A.1, step I2 -> I3 and Claim 11, p. 27; Definition 2 (canonical instances), p. 7.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_rescale_invariance {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I I' : Instance N M) (hpos : ∀ j, 0 < I.w j)
    (s V : ℝ) (hs : 0 < s) (hV : 0 < V) (hw : ∀ j, I'.w j = I.w j / s)
    (i : N) (hv : ∀ e, I'.v i e = I.v i e / V) :
    WMMS I' i = WMMS I i / V ∧
      ∀ (α : ℝ) (T : Finset M), I'.cost i T ≤ α * WMMS I' i ↔ I.cost i T ≤ α * WMMS I i := by sorry

end ChoresWMMS
