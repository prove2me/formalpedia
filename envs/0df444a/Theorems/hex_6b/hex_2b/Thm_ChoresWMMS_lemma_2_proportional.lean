-- Prove2me | Theorems.hex_6b.hex_2b.Thm_ChoresWMMS_lemma_2_proportional
-- name    : ChoresWMMS.lemma_2_proportional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:38:14.746605+00:00
-- url     : https://prove2.me/theorems/6b2b324f-cf19-5550-ae8e-80517e7f369c
-- title:
--   Theorem 4 instance: $v_a(M)=\sum_b w_b$ and $\mathrm{WMMS}_a=w_a v_a(M)/\sum_b w_b$
-- statement:
--   This records the conclusion of the proof of Lemma 2 (Section 5.1, p. 17), "every agent in $N$ is allocated a bundle with cost equal to her weight, and all the items are allocated". It says that the instance of Theorem 4 is proportional from every agent's point of view.
--
--   Let $k\ge2$ and consider the instance $I=(N,M,w,v)$ of Theorem 4 with groups $G_1,\dots,G_k$, $\Delta=2^k$, and weights $w_1=1$, $w_i=2^{i-2}/n_i$. For every agent $a$:
--
--   1. her total cost equals the total weight,
--   $$v_a(M)=\sum_{b\in N}w_b;$$
--   2. her weighted maximin share satisfies the proportionality identity
--   $$\mathrm{WMMS}_a=\frac{w_a\, v_a(M)}{\sum_{b\in N}w_b},$$
--   and hence $\mathrm{WMMS}_a=w_a$.
--
--   Item 2 is property (2) of the canonical-instance decomposition (Appendix A.1), here satisfied by the lower-bound instance. Together with item 1 it is the form in which Lemma 2 is used in Appendix C.
--
--   **Formalization Note** The instance is `thm4Instance k`. The paper takes $k>4/\epsilon^2$, but both items hold for every $k\ge2$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 5.1, proof of Lemma 2, p. 17: 'One can easily verify that every agent in N is allocated a bundle with cost equal to her weight, and all the items are allocated. Therefore, WMMS_i = w_i.'; property (2) of Appendix A.1, p. 26.

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

theorem lemma_2_proportional (k : ℕ) [NeZero k] (hk : 2 ≤ k) (a : T4Agent k) :
    (thm4Instance k).cost a Finset.univ = ∑ b, (thm4Instance k).w b ∧
    WMMS (thm4Instance k) a =
      (thm4Instance k).w a * (thm4Instance k).cost a Finset.univ / ∑ b, (thm4Instance k).w b := by sorry

end ChoresWMMS
