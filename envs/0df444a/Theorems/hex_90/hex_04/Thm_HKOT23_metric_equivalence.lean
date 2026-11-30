-- Prove2me | Theorems.hex_90.hex_04.Thm_HKOT23_metric_equivalence
-- name    : HKOT23.metric_equivalence
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-11-27T11:43:08.503988+00:00
-- url     : https://prove2.me/theorems/9004a575-af46-4485-a42e-cf158284b822
-- title:
--   Proposition 1.6 — equivalence of unitary-channel metrics
-- statement:
--   For unitary matrices $U,V$ in positive dimension, phase-insensitive operator distance and projective intrinsic distance obey $d_{op}\le d_{int}\le(\pi/2)d_{op}$. The full diamond norm $D$ obeys $D/2\le d_{op}\le D$.
-- source:
--   Haah et al., https://arxiv.org/pdf/2302.14066v2, Proposition 1.6, Eqs. (6)–(7), PDF p.4

import Definitions.hex_a3.hex_b0.Def_HKOT23_Metrics

set_option autoImplicit false

namespace HKOT23

/-- Proposition 1.6, Eqs. (6)–(7). -/
theorem metric_equivalence (d : ℕ) (hd : 0 < d) (U V : Unitary d) :
    phaseOperatorDistance U V ≤ phaseIntrinsicDistance U V ∧
    phaseIntrinsicDistance U V ≤ (Real.pi/2)*phaseOperatorDistance U V ∧
    fullDiamondDistance U V/2 ≤ phaseOperatorDistance U V ∧
    phaseOperatorDistance U V ≤ fullDiamondDistance U V := by sorry

end HKOT23
