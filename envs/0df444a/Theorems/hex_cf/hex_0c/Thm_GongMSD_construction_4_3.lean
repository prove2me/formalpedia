-- Prove2me | Theorems.hex_cf.hex_0c.Thm_GongMSD_construction_4_3
-- name    : GongMSD.construction_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:38.490724+00:00
-- url     : https://prove2.me/theorems/cf0cf9fe-1bc7-56f2-a0a7-8792b3bc3581
-- title:
--   Construction 4.3 — $8CCZ\to2CCZ$ at $d=2$ from the $\mathbb F_8$ Reed-Solomon code (45), binarization (48)
-- statement:
--   For every $\alpha\in\mathbb F_8$ with $\alpha^3=\alpha+1$: the matrix (45) with rows $\mathrm{ev}(x^2),\mathrm{ev}(x)$ (logical) and $\mathrm{ev}(1)$ on $(0,\alpha,\dots,\alpha^6,1)$ is an X-generator matrix satisfying Eq. (41) with $k=2$ and Z-distance $2$; its binarization in the self-dual normal basis (46) (entry $\gamma\mapsto(\mathrm{tr}(\gamma\alpha_i\alpha_j))_{i,j}$) is the printed matrix (48); and applying $\mathrm{CCZ}$ to the three qubits of every physical qudit implements, up to Clifford corrections, $\mathrm{CCZ}$ on logical qubits $1,2,3$ and on $4,5,6$ (the binary rows of the two logical rows).
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - encoding: $\mathbb F_8=\mathbb F_2(\alpha)$, $\alpha^3=\alpha+1$ → every $\alpha\in$ `GaloisField 2 3` with $\alpha^3=\alpha+1$; reason: all such roots are Frobenius conjugates; the statement holds for the paper's root
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.3, p. 27

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.3** (`8CCZ → 2CCZ` at `d = 2`; arXiv:2608.09727v1, pp. 27-28). For every
`α ∈ F_8` with `α³ = α + 1`: the Reed-Solomon matrix (45) (rows `ev(x²), ev(x)` logical, `ev(1)`) is
an X-generator matrix satisfying Eq. (41) with `k = 2` and Z-distance `2`; its binarization in the
self-dual normal basis (46) is the matrix (48); and `CCZ` on the three qubits of every physical qudit
implements `CCZ` on logical qubits `(1,2,3)` and on `(4,5,6)` (the binary rows of the two logical
rows) up to Clifford corrections. -/
theorem construction_4_3 (α : BinField 3) (hα : α ^ 3 = α + 1) :
    IsXGenerator (mat43 α) 2 ∧ Eq41 (mat43 α) 2 ∧ zDistance (mat43 α) 2 = 2 ∧
      (∀ (a : Fin 3) (i : Fin 3) (c : Fin 8) (j : Fin 3),
        mat48bin ⟨3 * a.val + i.val, by omega⟩ ⟨3 * c.val + j.val, by omega⟩ =
          tr (mat43 α a c * basis46 α i * basis46 α j)) ∧
      ImplementsUpToClifford 4
        (binExponent 4 (basis46 α) (fun b => 2 * liftBit 4 (b 0 * b 1 * b 2)) (mat43 α))
        (fun w => 2 * liftBit 4 (w (0, 0) * w (0, 1) * w (0, 2)) +
          2 * liftBit 4 (w (1, 0) * w (1, 1) * w (1, 2))) := by sorry

end GongMSD
