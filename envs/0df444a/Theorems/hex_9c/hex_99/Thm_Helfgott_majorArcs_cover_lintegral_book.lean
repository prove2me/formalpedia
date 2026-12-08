-- Prove2me | Theorems.hex_9c.hex_99.Thm_Helfgott_majorArcs_cover_lintegral_book
-- name    : Helfgott.majorArcs_cover_lintegral_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T03:49:58.950555+00:00
-- url     : https://prove2.me/theorems/9c99181b-dca5-59d7-8f16-84e0a7a7b3eb
-- title:
--   Covering lemma: lintegral over the major arcs is bounded by the sum over the arcs
-- statement:
--   For any measurable function $g\colon\mathbb{T}\to[0,\infty]$, the $\int^-$-integral of $g$ over the major arcs $\mathfrak M_{\delta_0,K}$ is at most the sum, over all $q\in Q_{\mathrm{set}}(K)$ and all $b\in B_{\mathrm{set}}(q)$, of the $\int^-$-integral of $g$ over the arc $\mathrm{arc}(q,b)$ of radius $\delta_0K/(q\tilde{\,}x)$. It is the set-theoretic covering $\mathfrak M_{\delta_0,K}\subseteq\bigcup_{q,b}\mathrm{arc}(q,b)$ together with subadditivity of the Haar measure on $\mathbb{T}$.
-- source:
--   TernaryGoldbach/MinorArcs/LargeSieveArcs.lean: integral_majorArcs_le (adapted to the additive circle, no periodisation needed)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
open MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace Helfgott

theorem majorArcs_cover_lintegral_book (g : AddCircle (1 : ℝ) → ℝ≥0∞) {δ₀ : ℝ} {K : ℕ} {x : ℝ} :
    ∫⁻ α in majorArcs δ₀ K x, g α ∂(AddCircle.haarAddCircle) ≤
      ∑ q ∈ Qset (K : ℝ), ∑ b ∈ Bset q,
        ∫⁻ α in arc δ₀ (K : ℝ) x q b, g α ∂(AddCircle.haarAddCircle) := by sorry

end Helfgott
