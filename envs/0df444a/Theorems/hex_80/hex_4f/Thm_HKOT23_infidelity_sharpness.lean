-- Prove2me | Theorems.hex_80.hex_4f.Thm_HKOT23_infidelity_sharpness
-- name    : HKOT23.infidelity_sharpness
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-11-27T11:53:46.328316+00:00
-- url     : https://prove2.me/theorems/804f8bfc-49d5-4e9c-a846-c185e1860cc5
-- title:
--   Proposition 1.9 — sharpness of both comparison constants
-- statement:
--   Fix a unitary $V$ in dimension $d\ge2$, excluding phase-equivalent pairs in the suprema. In even dimension, $\sup_U F(U,V)/D(U,V)^2=1/4$. In every such dimension, $\sup_U D(U,V)^2/F(U,V)=2d$.
-- source:
--   Haah et al., https://arxiv.org/pdf/2302.14066v2, Proposition 1.9, Eq. (12), PDF p.5

import Definitions.hex_a3.hex_b0.Def_HKOT23_Metrics

set_option autoImplicit false

namespace HKOT23

/-- Proposition 1.9, Eq. (12), with the phase-equivalent pairs excluded. -/
theorem infidelity_sharpness (d : ℕ) (hd : 2 ≤ d) (V : Unitary d) :
    (Even d → sSup {r | ∃ U : Unitary d, 0 < phaseOperatorDistance U V ∧
      r=entanglementInfidelity U V/(fullDiamondDistance U V)^2}=1/4) ∧
    sSup {r | ∃ U : Unitary d, 0 < phaseOperatorDistance U V ∧
      r=(fullDiamondDistance U V)^2/entanglementInfidelity U V}=2*(d:ℝ) := by sorry

end HKOT23
