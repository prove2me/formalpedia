-- Prove2me | Theorems.hex_d3.hex_14.Thm_GongMSD_construction_4_1
-- name    : GongMSD.construction_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:28.628176+00:00
-- url     : https://prove2.me/theorems/d3149a6e-50b9-528a-a312-9999181fb743
-- title:
--   Construction 4.1 — $64T\to2\mathrm{TOF}^\#$ at $d=4$ from the $[[64,15]]$ Reed-Muller code
-- statement:
--   Binary code on the 64 points of $\mathbb F_2^6$: X logicals the 15 monomials $x_ix_j$ ($i<j$, numbered $1,\dots,15$ lexicographically: $x_1x_2,x_1x_3,\dots,x_5x_6$), X stabilizers $1,x_1,\dots,x_6$. It is an X-generator matrix with Z-distance $4$ and X-distance $16$; transversal $T$ implements, up to Clifford corrections (Eq. (38) mod 8), the CCZ circuit with a CCZ on every triple of logicals whose product is $x_1\cdots x_6$; and with logicals $3,4,7,8,12$ ($x_1x_4,x_1x_5,x_2x_4,x_2x_5,x_3x_6$) set to $|0\rangle$, the remaining action is, up to Clifford corrections, $\mathrm{TOF}^\#$ on logicals $(10,15,1,11,14)$ times $\mathrm{TOF}^\#$ on $(2,9,13,5,6)$, i.e. on $\{1,10,11,14,15\}$ and $\{2,5,6,9,13\}$.
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - reading: "two decoupled TOF# gates on logicals {1,10,11,14,15} and {2,5,6,9,13}" → the exponents $z_{10}z_{15}z_1+z_1z_{11}z_{14}$ and $z_2z_9z_{13}+z_{13}z_5z_6$ (TOF# with the shared qubit in the middle); reason: the five-element sets fix TOF# up to the order of its qubits; the order is the one forced by the CCZ triples
--   - encoding: the 64 points of $\mathbb F_2^6$ → columns labelled by $\mathbb F_2^6$ itself; reason: the protocol does not depend on the column order
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.1, p. 25

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.1** (`64T → 2TOF#` at `d = 4`; arXiv:2608.09727v1, p. 25). The binary
Reed-Muller code on `F_2⁶` with X logicals `x_ix_j` (`i < j`, numbered `1,…,15` lexicographically) and
X stabilizers `1, x_1, …, x_6` has Z-distance `4` and X-distance `16`; transversal `T` implements, up
to Clifford corrections, `CCZ` on every triple of logicals whose product is `x_1⋯x_6`; and with the
logicals `3, 4, 7, 8, 12` set to `0`, the remaining action is `TOF#` on `(10, 15, 1, 11, 14)` times
`TOF#` on `(2, 9, 13, 5, 6)` (logicals `{1,10,11,14,15}` and `{2,5,6,9,13}`). -/
theorem construction_4_1 :
    IsXGenerator mat41 15 ∧ zDistance mat41 15 = 4 ∧ xDistance mat41 15 = 16 ∧
      ImplementsUpToClifford 8 (tExponent (fun _ => 1) mat41)
        (fun z => 4 * ∑ a : Fin 22, ∑ b : Fin 22, ∑ c : Fin 22,
          if a < b ∧ b < c ∧ c.val < 15 ∧ ∀ x, mat41 a x * mat41 b x * mat41 c x = ∏ i, x i
          then liftBit 8 (z a * z b * z c) else 0) ∧
      ImplementsUpToClifford 8
        (fun z => tExponent (fun _ => 1) mat41
          (fun a => if a.val ∈ ({2, 3, 6, 7, 11} : Finset ℕ) then 0 else z a))
        (fun z =>
          let tof : (Fin 5 → Fin 22) → ZMod 8 := fun e =>
            liftBit 8 (z (e 0) * z (e 1) * z (e 2) + z (e 2) * z (e 3) * z (e 4))
          4 * tof ![9, 14, 0, 10, 13] + 4 * tof ![1, 8, 12, 4, 5]) := by sorry

end GongMSD
