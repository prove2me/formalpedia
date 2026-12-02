-- Prove2me | Theorems.hex_c1.hex_d2.Thm_Prove2MeJointEulerian_joint_equidistribution
-- name    : Prove2MeJointEulerian.joint_equidistribution
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-02T05:06:35.951231+00:00
-- url     : https://prove2.me/theorems/c1d29fa3-a995-560b-83b6-f1901ebd9cab
-- title:
--   Equality of every bivariate Eulerian coefficient
-- statement:
--   For all lengths n and nonnegative counts d and e, the number of permutations avoiding 2134, 42153 and 24153 with d descents and e inverse descents equals the number avoiding 2143, 42135 and 24135 with d ascents and e inverse ascents. [Original source](https://arxiv.org/html/2209.12137#S6) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/chern-fu-lin-joint-eulerian/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/chern-fu-lin-joint-eulerian/AUDIT.md)
-- source:
--   Chern–Fu–Lin, arXiv:2209.12137, Conjecture 6.2, https://arxiv.org/html/2209.12137#S6

import Definitions.hex_ae.hex_4d.Def_Prove2MeJointEulerian

open Prove2MeJointEulerian

open scoped BigOperators

theorem Prove2MeJointEulerian.joint_equidistribution (n d e : ℕ) :
    countX n d e = countY n d e := by sorry
