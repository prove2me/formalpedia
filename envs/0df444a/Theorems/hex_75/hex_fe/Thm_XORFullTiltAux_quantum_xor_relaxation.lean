-- Prove2me | Theorems.hex_75.hex_fe.Thm_XORFullTiltAux_quantum_xor_relaxation
-- name    : XORFullTiltAux.quantum_xor_relaxation
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T17:25:52.551597+00:00
-- url     : https://prove2.me/theorems/75feada7-512d-5050-821a-72f3f6de9af3
-- title:
--   Quantum value does not decrease under XOR relaxation
-- statement:
--   The quantum half of Lemma 3.3: for a tilted XOR game $G$, the quantum
--   value of the XOR relaxation is at least the quantum value of the tilted game,
--   $$\omega^*\bigl(G_{\mathrm{XOR}}\bigr)\ge \omega^*(G).$$
--   Every tensor-product strategy for the tilted game can be transported to one for
--   the relaxation with the same value: keep the shared state and Bob's
--   measurements, and set Alice's measurement at the distinguished question to the
--   deterministic false-answer measurement. Hence the tilted value set is contained
--   in the relaxed value set, and taking suprema gives the inequality. This is one
--   of the two literal conjuncts of the mission's Lemma 3.3 and remains an open
--   obligation.
-- source:
--   Richard Cleve, Eric Culf, Aviv Taller, XOR Games at Full Tilt: The Hardness of Binary Nonlocal Games, STOC 2027 submission #396, Lemma 3.3, p.17; definitions from XORFullTilt_Hardness_TiltedGame.

import Mathlib
import Definitions.hex_a2.hex_94.Def_XORFullTilt_Hardness_TiltedGame

set_option autoImplicit false
open Matrix Kronecker

namespace XORFullTiltAux

/-- Literal quantum conjunct of Lemma 3.3: the quantum value of the XOR
relaxation is at least that of the tilted game. -/
theorem quantum_xor_relaxation {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (G : XORFullTilt.Hardness.TiltedGame X Y) :
    XORFullTilt.Hardness.quantumValue (XORFullTilt.Hardness.xorRelaxation G).game ≥
      XORFullTilt.Hardness.quantumValue G.game := by sorry

end XORFullTiltAux
