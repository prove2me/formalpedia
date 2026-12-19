-- Prove2me | Theorems.hex_8b.hex_6c.Thm_DeliberationMatching_lemma_5_10
-- name    : DeliberationMatching.lemma_5_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:14.205987+00:00
-- url     : https://prove2.me/theorems/8b6c080f-985c-58b1-b1e5-c90e86091114
-- title:
--   Lemma 5.10 — $f(AC)=1-\lambda^*$ forces $|AC|\in[1/4,1/2]$; $f(CB)=\lambda^*$ forces $|CB|\in[1/2,3/4]$
-- statement:
--   With $(\lambda^*,w^*)$ and normalized masses: if $a=|AC|\in[0,1]$, $W=W_{AC}\in[0,\min(a,1-a)]$ and $(a+w^*W)/(1+w^*\min(a,1-a))=1-\lambda^*$, then $1/4\le a\le1/2$; if $c=|CB|\in[0,1]$, $V=W_{CB}\in[0,\min(c,1-c)]$ and $(c+w^*V)/(1+w^*\min(c,1-c))=\lambda^*$, then $1/2\le c\le3/4$; in particular, when both hold, $|AC|\le|CA|$ and $|BC|\le|CB|$.
--
--   Differences from the source:
--   - encoding: |AC|, |CB|, W_AC, W_CB of an instance with f(AC) = (|AC| + w W_AC)/(1 + w|M_AC|) → normalized reals a, c ∈ [0, 1] and W ∈ [0, min(a, 1 − a)], V ∈ [0, min(c, 1 − c)] with the same formula; reason: Appendix A.1 normalizes n = 1; every maximum matching has |M| = min(a, 1 − a) and 0 ≤ W ≤ |M|, which is all the lemma uses
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Lemma 5.10, p. 20 (PDF 22); proof in Appendix A

import Mathlib
import Definitions.hex_91.hex_bd.Def_DeliberationMatching_OptimalParameters

set_option autoImplicit false

namespace DeliberationMatching

/-- **Lemma 5.10** (arXiv:2511.00986v2, p. 20; proved in Appendix A), in normalized masses
(`n = 1`): with `(λ*, w*)`, if `f(AC) = (a + w* W)/(1 + w* min(a, 1 − a)) = 1 − λ*` for
`a = |AC| ∈ [0, 1]` and `W = W_AC ∈ [0, min(a, 1 − a)]`, then `1/4 ≤ a ≤ 1/2`; if
`f(CB) = (c + w* V)/(1 + w* min(c, 1 − c)) = λ*` for `c = |CB|` and `V = W_CB ∈ [0, min(c, 1 − c)]`,
then `1/2 ≤ c ≤ 3/4`; in particular when both hold, `|AC| ≤ |CA|` and `|BC| ≤ |CB|`. -/
theorem lemma_5_10 :
    (∀ a W : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ W → W ≤ min a (1 - a) →
      (a + wStar * W) / (1 + wStar * min a (1 - a)) = 1 - lamStar → 1 / 4 ≤ a ∧ a ≤ 1 / 2) ∧
    (∀ c V : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ V → V ≤ min c (1 - c) →
      (c + wStar * V) / (1 + wStar * min c (1 - c)) = lamStar → 1 / 2 ≤ c ∧ c ≤ 3 / 4) ∧
    (∀ a W c V : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ W → W ≤ min a (1 - a) →
      0 ≤ c → c ≤ 1 → 0 ≤ V → V ≤ min c (1 - c) →
      (a + wStar * W) / (1 + wStar * min a (1 - a)) = 1 - lamStar →
      (c + wStar * V) / (1 + wStar * min c (1 - c)) = lamStar →
      a ≤ 1 - a ∧ 1 - c ≤ c) := by sorry

end DeliberationMatching
