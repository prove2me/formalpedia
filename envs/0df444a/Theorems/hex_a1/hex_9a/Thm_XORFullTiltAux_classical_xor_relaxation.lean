-- Prove2me | Theorems.hex_a1.hex_9a.Thm_XORFullTiltAux_classical_xor_relaxation
-- name    : XORFullTiltAux.classical_xor_relaxation
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T17:24:06.765456+00:00
-- url     : https://prove2.me/theorems/a19a7f58-80e3-5c8b-81a0-be9fe2bb5ea7
-- title:
--   Classical value is unchanged by XOR relaxation
-- statement:
--   The classical half of Lemma 3.3: for a tilted XOR game $G$, passing to
--   its XOR relaxation leaves the classical value unchanged,
--   $$\omega\bigl(G_{\mathrm{XOR}}\bigr)=\omega(G).$$
--   At the distinguished question the tilted game ignores Alice's output, and the
--   relaxation replaces the acceptance rule everywhere by
--   $a\oplus b=f(x,y)$. It is proved by transporting each deterministic strategy
--   from one game to the other without changing its value. This is one of the two
--   literal conjuncts of the mission's Lemma 3.3.
-- source:
--   Richard Cleve, Eric Culf, Aviv Taller, XOR Games at Full Tilt: The Hardness of Binary Nonlocal Games, STOC 2027 submission #396, Lemma 3.3, p.17; definitions from XORFullTilt_Hardness_TiltedGame.

import Mathlib
import Definitions.hex_a2.hex_94.Def_XORFullTilt_Hardness_TiltedGame

set_option autoImplicit false
open Matrix Kronecker

namespace XORFullTiltAux

/-- Literal classical conjunct of Lemma 3.3: replacing a tilted XOR game by its
XOR relaxation does not change its classical value. -/
theorem classical_xor_relaxation {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (G : XORFullTilt.Hardness.TiltedGame X Y) :
    XORFullTilt.Hardness.classicalValue (XORFullTilt.Hardness.xorRelaxation G).game =
      XORFullTilt.Hardness.classicalValue G.game := by sorry

end XORFullTiltAux
