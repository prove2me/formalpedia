-- Prove2me | Theorems.hex_aa.hex_7e.Thm_HKOT23_infidelity_comparison
-- name    : HKOT23.infidelity_comparison
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-11-27T11:48:07.008021+00:00
-- url     : https://prove2.me/theorems/aa7ee021-02a3-50a8-9213-40a5da213f90
-- title:
--   Proposition 1.9 — entanglement infidelity and diamond norm
-- statement:
--   For unitary channels in positive dimension $d$, their entanglement infidelity $F$ and full diamond norm difference $D$ satisfy $$4F\le D^2\le 2dF.$$ Sharpness is stated separately.
-- source:
--   Haah et al., https://arxiv.org/pdf/2302.14066v2, Proposition 1.9, Eq. (11), PDF p.5

import Definitions.hex_a3.hex_b0.Def_HKOT23_Metrics

set_option autoImplicit false

namespace HKOT23

/-- Proposition 1.9, Eq. (11). The sharpness clauses of Eq. (12) are separate. -/
theorem infidelity_comparison (d : ℕ) (hd : 0 < d) (U V : Unitary d) :
    4*entanglementInfidelity U V ≤ fullDiamondDistance U V^2 ∧
    fullDiamondDistance U V^2 ≤ 2*(d:ℝ)*entanglementInfidelity U V := by sorry

end HKOT23
