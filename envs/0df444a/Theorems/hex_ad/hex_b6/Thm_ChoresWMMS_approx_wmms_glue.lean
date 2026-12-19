-- Prove2me | Theorems.hex_ad.hex_b6.Thm_ChoresWMMS_approx_wmms_glue
-- name    : ChoresWMMS.approx_wmms_glue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:14:38.56621+00:00
-- url     : https://prove2.me/theorems/adb6d425-a494-55db-abaf-f6a2e4e51093
-- title:
--   Gluing an $\alpha$-WMMS and a $\beta$-WMMS allocation of two blocks gives $(\alpha+\beta)$-WMMS
-- statement:
--   Algorithms for WMMS often treat separate blocks of chores separately. Algorithm 1 (Section 4) processes items in order and the analysis splits them into prefix blocks. Wang et al.'s approach (Section 2.2, p. 6) handles the large items and the remaining items differently. This lemma states the basic composition principle: approximate WMMS guarantees for two disjoint blocks add up.
--
--   Let $I=(N,M\sqcup M',w,v)$ have positive weights and nonnegative costs. Let $I|_M$ and $I|_{M'}$ be its restrictions to the two blocks, with the same agents and weights. Let $\alpha,\beta\ge0$. If $A_1$ is an $\alpha$-WMMS allocation of $I|_M$ and $A_2$ is a $\beta$-WMMS allocation of $I|_{M'}$, then the combined allocation $A$, which assigns $e\in M$ according to $A_1$ and $e'\in M'$ according to $A_2$, is an $(\alpha+\beta)$-WMMS allocation of $I$:
--   $$
--   v_i(A_i)\le(\alpha+\beta)\,\mathrm{WMMS}_i(I)\qquad\text{for every agent }a_i.
--   $$
--
--   The proof uses only that each block's WMMS is at most the WMMS of the whole instance (`ChoresWMMS.wmms_split_bounds`).
--
--   **Formalization Note** The combined allocation is `Sum.elim A₁ A₂` on the sum type `M ⊕ M'`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 2.2 Technical Overview, p. 6 (block-wise allocation of large and small items); Definition 1, p. 6.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem approx_wmms_glue {N M M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] [Fintype M'] [DecidableEq M'] (I : Instance N (M ⊕ M'))
    (hpos : ∀ j, 0 < I.w j) (hnn : ∀ i e, 0 ≤ I.v i e) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (A1 : M → N) (A2 : M' → N)
    (h1 : IsApproxWMMS (⟨I.w, fun k e => I.v k (Sum.inl e)⟩ : Instance N M) α A1)
    (h2 : IsApproxWMMS (⟨I.w, fun k e => I.v k (Sum.inr e)⟩ : Instance N M') β A2) :
    IsApproxWMMS I (α + β) (Sum.elim A1 A2) := by sorry

end ChoresWMMS
