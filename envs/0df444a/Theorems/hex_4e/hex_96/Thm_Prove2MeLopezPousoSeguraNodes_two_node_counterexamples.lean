-- Prove2me | Theorems.hex_4e.hex_96.Thm_Prove2MeLopezPousoSeguraNodes_two_node_counterexamples
-- name    : Prove2MeLopezPousoSeguraNodes.two_node_counterexamples
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:55.436497+00:00
-- url     : https://prove2.me/theorems/4e96982b-c367-526a-a8ed-3ed494620575
-- title:
--   Both inequalities fail on the exact two-node rule
-- statement:
--   For the two-node Gauss–Legendre rule, the ratio at the positive secondary node and the partial-moment ratio at the first interior intermediate node are equal, and both excesses over one are strictly larger than π²/75. [Original source](https://link.springer.com/article/10.1186/s13660-025-03283-w) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/lopez-pouso-segura-quadrature/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/lopez-pouso-segura-quadrature/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/LopezPousoSegura.lean)
-- source:
--   López Pouso and Segura, Uniform relations between the Gauss–Legendre nodes and weights, Conjectures 3 and 7, https://link.springer.com/article/10.1186/s13660-025-03283-w

import Definitions.hex_37.hex_f8.Def_Prove2MeLopezPousoSeguraNodes

open Prove2MeLopezPousoSeguraNodes

open scoped BigOperators

theorem Prove2MeLopezPousoSeguraNodes.two_node_counterexamples :
    ∃ x : Fin 2 → ℝ, Nodes x ∧ secondary x 1 ≠ 0 ∧
      1-(boundary x 1)^2 ≠ 0 ∧
      Real.pi^2/75 < x 1/secondary x 1-1 ∧
      x 1/secondary x 1 = partialMoment x 1/(1-(boundary x 1)^2) := by sorry
