-- Prove2me | Theorems.hex_58.hex_be.Thm_GaloisQudits_Review_pauli_commutation
-- name    : GaloisQudits.Review.pauli_commutation
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:16.838474+00:00
-- url     : https://prove2.me/theorems/58becdde-a852-54d9-b53a-8686d2a2151d
-- title:
--   Sec. 2.2, Eq. (15) — Pauli commutation relation
-- statement:
--   For Galois-qudit Paulis on any finite set of qudits and any $\beta,\gamma\in\mathbb F_q^n$,
--   $$X^\beta Z^\gamma X^\beta Z^\gamma=(-1)^{\operatorname{tr}(\beta\cdot\gamma)}\,I .$$
--   For one qudit, $\beta\cdot\gamma=\beta\gamma$ and this is Eq. (15).
--
--   The relation shows that $X^\beta$ and $Z^\gamma$ commute exactly when $\operatorname{tr}(\beta\cdot\gamma)=0$.
--
--   Differences from the source:
--   - generalization: Eq. (15) displayed for one qudit → stated for n qudits (a finite set of sites); reason: p. 14 asserts all properties carry over to n qudits; n = 1 recovers the displayed statement
-- source:
--   A. Wills, A Review of Galois Qudits, arXiv:2605.18981v1, Sec. 2.2, Eq. (15), p. 5

import Mathlib
import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace
import Definitions.hex_c1.hex_7c.Def_GaloisQudits_Review_Pauli

set_option autoImplicit false

namespace GaloisQudits.Review

/-- Sec. 2.2, Eq. (15) (arXiv:2605.18981v1, p. 5): `X^β Z^γ X^β Z^γ = (-1)^{tr(β·γ)} I`, stated for
any finite set of qudits (one qudit is `ι = Fin 1`). -/
theorem pauli_commutation {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] (β γ : ι → F) :
    pauliX β * pauliZ γ * pauliX β * pauliZ γ = chi F (β ⬝ᵥ γ) • (1 : Matrix (ι → F) (ι → F) ℂ) := by sorry

end GaloisQudits.Review
