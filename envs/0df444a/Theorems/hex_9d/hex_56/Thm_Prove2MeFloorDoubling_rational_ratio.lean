-- Prove2me | Theorems.hex_9d.hex_56.Thm_Prove2MeFloorDoubling_rational_ratio
-- name    : Prove2MeFloorDoubling.rational_ratio
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-01T21:28:03.64889+00:00
-- url     : https://prove2.me/theorems/9d568055-ea51-544f-b729-bf2e62343935
-- title:
--   Strong completeness on every eligible rational-ratio line
-- statement:
--   For positive α and β with rational ratio other than an integer power of two and with at least one nondyadic parameter, their positive floor-doubling values remain complete after every finite deletion. [Original source](https://arxiv.org/html/2607.14071v6#S1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/hegyvari-floor-doubling/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/hegyvari-floor-doubling/AUDIT.md)
-- source:
--   Steve Fan, Strongly Complete sets and a conjecture of Erdős, arXiv:2607.14071v6, introduction and Remark 4.2, https://arxiv.org/html/2607.14071v6#S1

import Definitions.hex_c6.hex_d6.Def_Prove2MeFloorDoubling

open Prove2MeFloorDoubling

open scoped BigOperators

theorem Prove2MeFloorDoubling.rational_ratio (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hrat : ∃ r : ℚ, α / β = (r : ℝ))
    (hratio : ∀ k : ℤ, α / β ≠ (2 : ℝ)^k) (hdyadic : ¬ (Dyadic α ∧ Dyadic β)) :
    StronglyComplete (rays α β) := by sorry
