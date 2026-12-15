-- Prove2me | Theorems.hex_8e.hex_3d.Thm_GongMSD_construction_4_15
-- name    : GongMSD.construction_4_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:58.709484+00:00
-- url     : https://prove2.me/theorems/8e3de05c-afff-56a6-9906-29f9f773061a
-- title:
--   Construction 4.15 — $4CS\to1CS$ at $d=2$ from the $\mathbb F_4$ Reed-Solomon code (68) and its gadget (69)
-- statement:
--   For every $\omega\in\mathbb F_4$ with $\omega^2=\omega+1$, the matrix (68) $((0,1,\omega,\omega^2);(1,1,1,1))$ is an X-generator matrix satisfying Eq. (67) with $k=1$ and Z-distance $2$; and on the binarized and gadgetized binary code (69) (right), transversal $T$ with metric $\Gamma=(1,1,-1,1,1,-1,1,1,-1,1,1,-1)$ has phase exponent (Eq. (38)) $2x_1y_1$ (logical $CS$) plus a diagonal-Clifford exponent mod 8.
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - encoding: $\mathbb F_4=\{0,1,\omega,\omega^2\}$, $\omega^2=\omega+1$ → every $\omega\in$ `GaloisField 2 2` with $\omega^2=\omega+1$; reason: the two roots are conjugate; the paper's $\omega$ is one of them
--   - reading: "indeed gives logical CS (up to Clifford corrections)" → exponent $-2z_1z_2$ is a diagonal-Clifford exponent mod 8 in all four row variables; reason: Sec. 4.1 semantics
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.15, p. 32

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.15** (`4CS → 1CS` at `d = 2`; arXiv:2608.09727v1, pp. 32-33). For every
`ω ∈ F_4` with `ω² = ω + 1`, the matrix (68) is an X-generator matrix satisfying Eq. (67) with
`k = 1` and Z-distance `2`; and on the gadgetized binary code (69) (right), transversal `T` with metric
`Γ = (1,1,-1)^{×4}` has exponent `2 x₁y₁` (logical `CS`) up to a diagonal-Clifford exponent mod 8. -/
theorem construction_4_15 (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    IsXGenerator (mat415 ω) 1 ∧ ThreeOrth (mat415 ω) 1 ∧ zDistance (mat415 ω) 1 = 2 ∧
      ImplementsUpToClifford 8
        (tExponent (fun i : Fin 12 => if i.val % 3 = 2 then -1 else 1)
          ![![0,0,0, 1,0,1, 0,1,1, 1,1,0], ![0,0,0, 0,1,1, 1,1,0, 1,0,1],
            ![1,0,1, 1,0,1, 1,0,1, 1,0,1], ![0,1,1, 0,1,1, 0,1,1, 0,1,1]])
        (fun z => 2 * liftBit 8 (z 0) * liftBit 8 (z 1)) := by sorry

end GongMSD
