-- Prove2me | Theorems.hex_8d.hex_c3.Thm_MindUpload_GainSeparation_exactDeterminantRangeForGainAudit
-- name    : MindUpload.GainSeparation.exactDeterminantRangeForGainAudit
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T02:31:17.754385+00:00
-- url     : https://prove2.me/theorems/8dc3063c-cf24-53eb-8e8e-649974872ab1
-- title:
--   Exact determinant range for auditing a gain-only response explanation
-- statement:
--   Compare nonnegative responses to two stimuli under two experimental conditions. Write a possible response matrix as $\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$. Only the closed deterministic uncertainty intervals for its entries are known: $a\in[a_0,a_1]$, $b\in[b_0,b_1]$, $c\in[c_0,c_1]$, and $d\in[d_0,d_1]$. All lower endpoints are nonnegative, each interval is nonempty, and there are no shared constraints on how the entries may vary.
--
--   Prove that a proposed determinant $t$ is realizable by a matrix compatible with these intervals if and only if
--   $$a_0d_0-b_1c_1\le t\le a_1d_1-b_0c_0.$$
--   It is important that every value in the interval is attainable, not only the two extremes. In particular, a positive or negative determinant throughout the interval excludes every factorization of the compatible matrices into a condition gain and a common stimulus profile. If zero is in the interval, a rank-at-most-one matrix is compatible, but the data alone do not show that it generated the responses.
--
--   For example, if both diagonal entries are in $[3,4]$ and both off-diagonal entries are in $[1,2]$, every determinant is positive, with exact range $[5,15]$. The check applies to nonnegative entries under independently specified deterministic bounds; it is not a confidence test or a causal explanation and does not apply unchanged to signed responses or coupled errors.
-- source:
--   https://mind-upload.com/history.html

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace MindUpload.GainSeparation

theorem exactDeterminantRangeForGainAudit
    (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ t : ℝ)
    (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a₁) (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b₁)
    (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁) (hd₀ : 0 ≤ d₀) (hd : d₀ ≤ d₁) :
    (∃ a b c d : ℝ,
      a₀ ≤ a ∧ a ≤ a₁ ∧ b₀ ≤ b ∧ b ≤ b₁ ∧
      c₀ ≤ c ∧ c ≤ c₁ ∧ d₀ ≤ d ∧ d ≤ d₁ ∧ a*d-b*c = t) ↔
    a₀*d₀-b₁*c₁ ≤ t ∧ t ≤ a₁*d₁-b₀*c₀ := by sorry

end MindUpload.GainSeparation
