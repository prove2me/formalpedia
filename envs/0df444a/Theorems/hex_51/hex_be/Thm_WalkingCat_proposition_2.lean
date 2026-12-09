-- Prove2me | Theorems.hex_51.hex_be.Thm_WalkingCat_proposition_2
-- name    : WalkingCat.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T10:09:08.742664+00:00
-- url     : https://prove2.me/theorems/51beeced-5ff1-55b0-92ac-bd1146e4234d
-- title:
--   Proposition 2 — the circuit of Fig. 8(b) implements $T$
-- statement:
--   With an ancilla in $|H\rangle=\cos(\pi/8)|0\rangle+\sin(\pi/8)|1\rangle$ and a data qubit in an arbitrary state $|\psi\rangle$, run the circuit of Fig. 8(b): measure $Y\otimes Z$ (outcome $m_1$), if non-trivial apply $Z\otimes S$; measure $X$ on the ancilla (outcome $m_2$); apply $S$ to the data qubit; if $m_2$ is non-trivial apply $Z\otimes Z$. Then for each outcome pair $(m_1,m_2)$ there is $c_{m_1m_2}\in\mathbb C\setminus\{0\}$ such that for every $|\psi\rangle$ the output is
--   $$c_{m_1m_2}\;|+\rangle\otimes T|\psi\rangle,\qquad T=\mathrm{diag}(1,e^{i\pi/4}).$$
--   The circuit implements the $T$ gate in every branch.
--
--   It is the gadget the architecture uses to consume the H states of the MEK magic factory, two sequential $T$ gates per pair of magic states.
--
--   Differences from the source:
--   - encoding: "implements the gate $T$" (global phases ignored, App. G) → for every outcome branch, the branch map sends $|H\rangle\otimes|\psi\rangle$ to $c\,(|+\rangle\otimes T|\psi\rangle)$ with one nonzero $c$ independent of $|\psi\rangle$; reason: makes "up to global phase" and the branch amplitude explicit, and $c\neq0$ excludes the zero map.
--   - encoding: Pauli measurement with conditioned Clifford gates (Fig. 8 caption) → projectors $(I\pm P)/2$, the gate applied exactly on the outcome $-1$; reason: the standard projective-measurement semantics of the figure.
-- source:
--   arXiv:2604.19481v1, Proposition 2, p. 20; Fig. 8(b), p. 21

import Mathlib
import Definitions.hex_a9.hex_7e.Def_WalkingCat_Gates
import Definitions.hex_94.hex_1c.Def_WalkingCat_Fig8Circuits

namespace WalkingCat

/-- Proposition 2 (arXiv:2604.19481v1, p. 20): the circuit of Fig. 8(b), consuming one `|H⟩`
state, implements `T`, leaving the ancilla in `|+⟩`, in every outcome branch. -/
theorem proposition_2 : Implements circuitB ketH ketPlus gateT := by sorry

end WalkingCat
