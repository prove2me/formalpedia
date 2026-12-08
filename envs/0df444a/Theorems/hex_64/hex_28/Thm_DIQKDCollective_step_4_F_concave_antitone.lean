-- Prove2me | Theorems.hex_64.hex_28.Thm_DIQKDCollective_step_4_F_concave_antitone
-- name    : DIQKDCollective.step_4_F_concave_antitone
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:35.918778+00:00
-- url     : https://prove2.me/theorems/64285fd3-5b79-5a1c-9a5c-97d34e498943
-- title:
--   Proof, Step 4 — $F$ is concave and decreasing
-- statement:
--   The function $F(s)=h\big((1+\sqrt{(s/2)^2-1})/2\big)$, extended by $F(s)=1$ for $s\le2$, is concave and nonincreasing on $[0,2\sqrt2]$, and strictly decreasing on $[2,2\sqrt2]$.
--
--   Differences from the source:
--   - generalization: F defined for s ≥ 2 (the root is undefined below 2); Step 4 applies it to S_λ, which can be below 2 → F extended by F(s) = 1 on [0, 2]; concave and nonincreasing on [0, 2√2]; reason: the extension is still concave: the slope jumps from 0 to −1/(2 ln 2) at s = 2, a concave kink. On [2, 2√2] this is the printed claim
--   - reading: "F is a monotonically decreasing function" → nonincreasing on [0, 2√2] and strictly decreasing on [2, 2√2]; reason: F is constant on [0, 2] after the extension; it is strictly decreasing where the paper defines it
-- source:
--   Acín, Brunner, Gisin, Massar, Pironio, Scarani, Device-independent security of quantum cryptography against collective attacks, arXiv:quant-ph/0702152v2, Proof, Step 4, F concave and decreasing (p. 3)

import Mathlib
import Definitions.hex_74.hex_bf.Def_DIQKDCollective_Attack
import Definitions.hex_5a.hex_56.Def_DIQKDCollective_Qubit
import Definitions.hex_66.hex_f3.Def_DIQKDCollective_Bound

open Matrix
open scoped ComplexOrder Kronecker

namespace DIQKDCollective

/-- **Proof, Step 4, `F` concave and decreasing** (p. 3). `F(s) = h((1 + √((s/2)² − 1))/2)`,
extended by `F = 1` on `[0, 2]`, is concave and nonincreasing on `[0, 2√2]` and strictly
decreasing on `[2, 2√2]`. -/
theorem step_4_F_concave_antitone :
    ConcaveOn ℝ (Set.Icc 0 (2 * Real.sqrt 2)) Fbound ∧
      AntitoneOn Fbound (Set.Icc 0 (2 * Real.sqrt 2)) ∧
      StrictAntiOn Fbound (Set.Icc 2 (2 * Real.sqrt 2)) := by sorry

end DIQKDCollective
