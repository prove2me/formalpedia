-- Prove2me | Theorems.hex_77.hex_fc.Thm_BoundedPrimeGap_joint_admissible_diameter
-- name    : BoundedPrimeGap.joint_admissible_diameter
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-19T09:55:12.030502+00:00
-- url     : https://prove2.me/theorems/77fc8be5-14b1-5ae4-8995-2fa81179e6eb
-- title:
--   Explicit admissible 35-tuple has diameter 158
-- statement:
--   The explicit tuple `jointPositions` of $35$ offsets is admissible and its diameter equals $158$. This is the finite, checkable combinatorial input of the paper (Definition 5.88 / Theorem 5.89).
-- source:
--   Song and Yue, hexagon:2612.02650v1 — Definition 5.88 (def:joint_positions) and Theorem 5.89 (thm:joint_gaps). https://hexagonmath.org/2612.02650v1

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_78.hex_12.Def_HexagonJointPositions

namespace BoundedPrimeGap

theorem joint_admissible_diameter :
  IsAdmissible jointPositions ∧ diameter jointPositions = 158 := by
  sorry

end BoundedPrimeGap
