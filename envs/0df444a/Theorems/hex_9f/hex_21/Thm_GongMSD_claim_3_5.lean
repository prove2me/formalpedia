-- Prove2me | Theorems.hex_9f.hex_21.Thm_GongMSD_claim_3_5
-- name    : GongMSD.claim_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:36.884686+00:00
-- url     : https://prove2.me/theorems/9f218184-c54e-5150-bad4-29614a894943
-- title:
--   Claim 3.5 — one qudit $\mathrm{CCZ}$ plus Cliffords multiplies in $\mathbb F_{2^s}$
-- statement:
--   For every $s\ge1$ and every $\mathbb F_2$-basis $B$ of $\mathbb F_{2^s}$ there are $3s$-qubit Clifford unitaries $C_1,C_2$ such that $C_2\,\mathrm{CCZ}\,C_1|x\rangle|y\rangle|0\rangle=|x\rangle|y\rangle|xy\rangle$ for all $x,y\in\mathbb F_{2^s}$, where $\mathrm{CCZ}|x\rangle|y\rangle|z\rangle=(-1)^{\mathrm{tr}(xyz)}|x\rangle|y\rangle|z\rangle$ and each register is $s$ qubits through $B$.
--
--   Differences from the source:
--   - reading: "one use of a CCZ gate, and Clifford operations, is sufficient" → existence of Cliffords $C_1,C_2$ with $C_2\,\mathrm{CCZ}\,C_1$ acting as the multiplication on basis states; reason: the proof's circuit (Hadamards on the third register) is of this form for a self-dual basis; a basis change is a CNOT circuit
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Claim 3.5, p. 16

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Claim 3.5** (arXiv:2608.09727v1, p. 16). One qudit `CCZ` gate over `F_{2^s}` and Clifford
operations perform `|x⟩|y⟩|0⟩ ↦ |x⟩|y⟩|xy⟩` on three `s`-qubit registers (any basis `B`). -/
theorem claim_3_5 (s : ℕ) (hs : 1 ≤ s) (B : Module.Basis (Fin s) (ZMod 2) (BinField s)) :
    ∃ C₁ C₂ : QOp (Fin 3 × Fin s), IsClifford C₁ ∧ IsClifford C₂ ∧
      ∀ x y : BinField s,
        (C₂ * quditCCZ B 1 * C₁) *ᵥ quditKet B ![x, y, 0] = quditKet B ![x, y, x * y] := by sorry

end GongMSD
