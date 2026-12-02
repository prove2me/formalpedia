-- Prove2me | Theorems.hex_59.hex_09.Thm_Prove2MeFloorDoubling_strong_completeness
-- name    : Prove2MeFloorDoubling.strong_completeness
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-01T21:27:53.135718+00:00
-- url     : https://prove2.me/theorems/59093428-72ba-5a15-a3a4-fcbdf7cfba5d
-- title:
--   Strong completeness for two floor-doubling rays
-- statement:
--   If α and β are positive reals, α/β is not an integer power of two, and α and β are not both dyadic, their positive floor-doubling values form a strongly complete set. [Original source](https://arxiv.org/html/2607.14071v6#S1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/hegyvari-floor-doubling/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/hegyvari-floor-doubling/AUDIT.md) · [Yu–Chen Lean proof for irrational ratios](https://github.com/Andrewyzzz/erdos354/blob/c735d9389a79a2aa20fc04103d8890dd330b531e/formalization/Dyadic354/Main.lean)
-- source:
--   Steve Fan, Strongly Complete sets and a conjecture of Erdős, arXiv:2607.14071v6, introduction and Remark 4.2, https://arxiv.org/html/2607.14071v6#S1

import Definitions.hex_c6.hex_d6.Def_Prove2MeFloorDoubling

open Prove2MeFloorDoubling

open scoped BigOperators

theorem Prove2MeFloorDoubling.strong_completeness (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hratio : ∀ k : ℤ, α / β ≠ (2 : ℝ)^k) (hdyadic : ¬ (Dyadic α ∧ Dyadic β)) :
    StronglyComplete (rays α β) := by sorry
