-- Prove2me | Theorems.hex_64.hex_8a.Thm_CarbonPricingTraffic_lemma_5_6_endpoints_well_defined
-- name    : CarbonPricingTraffic.lemma_5_6_endpoints_well_defined
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T00:47:59.655033+00:00
-- url     : https://prove2.me/theorems/648a8bb7-3841-5f4d-a5be-34c3d686d537
-- title:
--   Lemma 5.6 (proof): $\underline\lambda=\min L([0,B])$ and $\overline\lambda$ are well defined
-- statement:
--   Let $L_{\le},L_{\ge}\subseteq\mathbb R_{\ge0}$; in Lemma 5.6 they are $L([0,B])$ and $L([B,\infty))$.
--
--   1. If $L_{\le}$ is nonempty and closed, it has a least element $\underline\lambda=\min L_{\le}\ge0$.
--   2. If $L_{\ge}$ is closed and bounded above, then
--   $$
--   \overline\lambda=\sup\bigl(L_{\ge}\cup\{0\}\bigr)
--   $$
--   is the greatest element of $L_{\ge}\cup\{0\}$, and $\overline\lambda\ge0$.
--
--   This is the remark in the proof of Lemma 5.6 that $\underline\lambda=\min L([0,B])$ is well-defined, "since $B$ is feasible (and by Theorem 4.1 implementable), and thus $L([0,B])$ is nonempty, bounded from below by $0$ and closed" (closedness is Claim 5.1). It also covers the finite case of the upper endpoint $\overline\lambda$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 5.6 (after Claim 5.1), p. 34

import Mathlib

namespace CarbonPricingTraffic

/-- **The endpoints of the price interval are well defined, in the proof of Lemma 5.6** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 34:
"`λ̲ = min L([0,B])` is well-defined, since ... `L([0,B])` is nonempty, bounded from below by `0`
and closed"). Let `L_le, L_ge ⊆ ℝ_{≥0}` (standing for `L([0,B])` and `L([B,∞))`).
1. If `L_le` is nonempty and closed, it has a least element `λ̲ ≥ 0`.
2. If `L_ge` is closed and bounded above, then `λ̄ = sup (L_ge ∪ {0})` is the greatest element of
   `L_ge ∪ {0}`, and `λ̄ ≥ 0`. -/
theorem lemma_5_6_endpoints_well_defined (Lle Lge : Set ℝ) (hle0 : ∀ l ∈ Lle, 0 ≤ l)
    (hge0 : ∀ l ∈ Lge, 0 ≤ l) :
    (Lle.Nonempty → IsClosed Lle → ∃ m, IsLeast Lle m ∧ 0 ≤ m) ∧
    (IsClosed Lge → BddAbove Lge →
      IsGreatest (Lge ∪ {0}) (sSup (Lge ∪ {0})) ∧ 0 ≤ sSup (Lge ∪ {0})) := by sorry

end CarbonPricingTraffic
