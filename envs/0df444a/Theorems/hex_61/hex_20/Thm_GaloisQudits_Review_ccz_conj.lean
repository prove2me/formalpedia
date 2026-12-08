-- Prove2me | Theorems.hex_61.hex_20.Thm_GaloisQudits_Review_ccz_conj
-- name    : GaloisQudits.Review.ccz_conj
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:36.09556+00:00
-- url     : https://prove2.me/theorems/6120b2f5-e726-59d6-a6fd-b13a28a292bb
-- title:
--   Sec. 2.2, Eq. (24) — $CCZ^\gamma$ from $CCZ$ by multiplication gates
-- statement:
--   For every $\gamma\in\mathbb F_q$ with $\gamma\neq0$,
--   $$CCZ^\gamma=M^{\gamma^{-1}}\cdot CCZ\cdot M^\gamma ,$$
--   where $CCZ=CCZ^1$ and both multiplication gates act on the first of the three qudits.
--
--   All gates $CCZ^\gamma$ with $\gamma\ne0$ are therefore equivalent to $CCZ$ up to Clifford gates.
--
--   Differences from the source:
--   - encoding: F_q, q = 2^s, s ≥ 1 → any finite field F with Algebra (ZMod 2) F; reason: these are exactly the fields F_{2^s}, s = dim_{F_2} F ≥ 1; same instances
-- source:
--   A. Wills, A Review of Galois Qudits, arXiv:2605.18981v1, Sec. 2.2, Eq. (24), p. 6

import Mathlib
import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace
import Definitions.hex_c1.hex_7c.Def_GaloisQudits_Review_Pauli
import Definitions.hex_0d.hex_7b.Def_GaloisQudits_Review_Gates

set_option autoImplicit false

namespace GaloisQudits.Review

/-- Sec. 2.2, Eq. (24) (arXiv:2605.18981v1, p. 6): for `γ ≠ 0`,
`CCZ^γ = M^{γ⁻¹} · CCZ · M^γ` with the multiplication gates on the first qudit. -/
theorem ccz_conj {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] (γ : F) (hγ : γ ≠ 0) :
    ccz γ = mulGateAt (0 : Fin 3) γ⁻¹ * ccz (1 : F) * mulGateAt (0 : Fin 3) γ := by sorry

end GaloisQudits.Review
