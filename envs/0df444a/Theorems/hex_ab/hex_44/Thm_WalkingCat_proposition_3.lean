-- Prove2me | Theorems.hex_ab.hex_44.Thm_WalkingCat_proposition_3
-- name    : WalkingCat.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T10:09:12.474487+00:00
-- url     : https://prove2.me/theorems/ab44ca11-0b0e-5dff-a486-ebeb2da0aae3
-- title:
--   Proposition 3 — the circuits of Fig. 8(c) and (d) implement $T\otimes T$ (corrected: ancilla output of (d) is $|0\rangle|0\rangle$)
-- statement:
--   Take two ancillas $h_1,h_2$, each prepared in $|H\rangle=\cos(\pi/8)|0\rangle+\sin(\pi/8)|1\rangle$, and two data qubits $q_1,q_2$ in an arbitrary two-qubit state $|\psi\rangle$. Each of the following circuits has $16$ outcome branches $(m_1,m_2,m_3,m_4)$.
--
--   1. **Fig. 8(c)** (destructive $X$ measurement, DMX): for every branch there is $c\neq0$ such that for every $|\psi\rangle$ the output is $c\;|+\rangle|+\rangle\otimes(T\otimes T)|\psi\rangle$.
--   2. **Fig. 8(d)** (destructive $Z$ measurement, DMZ): for every branch there is $c\neq0$ such that for every $|\psi\rangle$ the output is $c\;|0\rangle|0\rangle\otimes(T\otimes T)|\psi\rangle$.
--
--   Hence both circuits implement $T\otimes T$, consuming two H states and grouping the final measurement of both H states into a single destructive measurement. They are how the architecture consumes the pairs of H states produced by the CH2 magic factory.
--
--   Differences from the source:
--   - correction: Fig. 8(d) labels both H-state outputs $|+\rangle$ → circuit (d) is stated with ancilla output $|0\rangle|0\rangle$; reason: after the $Z$ measurements and the conditioned $X$ corrections each ancilla is in $|0\rangle$, so with $|+\rangle|+\rangle$ no branch has the claimed form (the normalized overlap with $|+\rangle|+\rangle\otimes(T\otimes T)|\psi\rangle$ is $1/2$ in all 16 branches), while the paper's own derivation of (d) — conjugating (c) by $H$ on the H-state qubits — turns the output $|+\rangle$ into $H|+\rangle=|0\rangle$; the claim about the data qubits, $T\otimes T$, is unchanged.
--   - encoding: "implement the gate $T\otimes T$" (global phases ignored) → for every outcome branch, $c\,(|\mathrm{out}\rangle\otimes(T\otimes T)|\psi\rangle)$ with one nonzero $c$ independent of $|\psi\rangle$; reason: makes "up to global phase" and the branch amplitude explicit, and $c\neq0$ excludes the zero map.
--   - encoding: Pauli measurement with conditioned Clifford gates, DMX/DMZ (Fig. 8 caption) → projectors $(I\pm P)/2$ with the gate applied exactly on outcome $-1$, DMX/DMZ as the two commuting single-qubit measurements of $h_1$ and $h_2$; reason: the standard projective-measurement semantics of the figure.
-- source:
--   arXiv:2604.19481v1, Proposition 3 and its proof, pp. 20-21; Fig. 8(c)-(d), p. 21

import Mathlib
import Definitions.hex_a9.hex_7e.Def_WalkingCat_Gates
import Definitions.hex_94.hex_1c.Def_WalkingCat_Fig8Circuits

namespace WalkingCat

open scoped Kronecker

/-- Proposition 3 (arXiv:2604.19481v1, p. 20), corrected output label of Fig. 8(d): the circuits
of Fig. 8(c) and (d), each consuming two `|H⟩` states, implement `T ⊗ T` in every outcome branch;
circuit (c) leaves the two ancillas in `|+⟩|+⟩` and circuit (d) leaves them in `|0⟩|0⟩`. -/
theorem proposition_3 :
    Implements circuitC (tensorVec ketH ketH) (tensorVec ketPlus ketPlus) (gateT ⊗ₖ gateT) ∧
      Implements circuitD (tensorVec ketH ketH) (tensorVec ketZero ketZero) (gateT ⊗ₖ gateT) := by sorry

end WalkingCat
