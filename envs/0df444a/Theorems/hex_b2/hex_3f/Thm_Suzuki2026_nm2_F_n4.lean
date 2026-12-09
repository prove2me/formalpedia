-- Prove2me | Theorems.hex_b2.hex_3f.Thm_Suzuki2026_nm2_F_n4
-- name    : Suzuki2026.nm2_F_n4
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:03:10.388011+00:00
-- url     : https://prove2.me/theorems/b23f9c30-1047-5f07-a809-eb1c83de1af7
-- title:
--   The $(4,2)$ invariant $F(\theta(t))=(7+\cos4t)/32$
-- statement:
--   For every $t$, $F(\theta(t))=(7+\cos4t)/32$, and $t\mapsto F(\theta(t))$ is strictly decreasing on $(0,\pi/4)$.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Section 2.5, example after Theorem 2

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem nm2_F_n4 :
    (∀ t : ℝ, Finv (theta4 t) = (7 + Real.cos (4 * t)) / 32) ∧
      StrictAntiOn (fun t => Finv (theta4 t)) (Set.Ioo 0 (Real.pi / 4)) := by sorry

end Suzuki2026
