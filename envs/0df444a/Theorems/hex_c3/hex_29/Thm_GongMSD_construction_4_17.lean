-- Prove2me | Theorems.hex_c3.hex_29.Thm_GongMSD_construction_4_17
-- name    : GongMSD.construction_4_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:55.215474+00:00
-- url     : https://prove2.me/theorems/c329f00a-ad65-5d51-88e9-71360cef787c
-- title:
--   Construction 4.17 — $16CS\to1CS$ at $d=4$ from the $\mathbb F_4$ Reed-Muller code, equal to the two-fold concatenation of Construction 4.15
-- statement:
--   On the 16 points of $\mathbb F_4^2$, the rows $\mathrm{ev}(xy)$ (logical) and $\mathrm{ev}(y^3),\mathrm{ev}(y^2),\mathrm{ev}(y),\mathrm{ev}(x),\mathrm{ev}(1)$ form an X-generator matrix satisfying Eq. (67) with $k=1$ and Z-distance $4$, and under $(x,y)\leftrightarrow(x_2,x_1)$ its logical row and stabilizer space coincide with those of the two-fold concatenation of Construction 4.15 (App. A.3). (The general $4^t\to1$, $d=2^t$ statement is the App. A.3 item.)
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - reading: "The two methods give equivalent protocols" → same logical row and same stabilizer space under the stated coordinate identification; reason: App. A.3 shows this correspondence
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.17, p. 33

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.17** (`16CS → 1CS` at `d = 4`; arXiv:2608.09727v1, p. 33). On `F_4²`, the rows
`ev(xy)` (logical), `ev(y³), ev(y²), ev(y), ev(x), ev(1)` form an X-generator matrix satisfying
Eq. (67) with `k = 1` and Z-distance `4`; and the protocol is the two-fold concatenation of
Construction 4.15 (App. A.3) under the identification `(x, y) ↔ (x_2, x_1)`: same logical row and same
stabilizer space. -/
theorem construction_4_17 (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    IsXGenerator (mat417 (F := BinField 2)) 1 ∧ ThreeOrth (mat417 (F := BinField 2)) 1 ∧
      zDistance (mat417 (F := BinField 2)) 1 = 4 ∧
      (∀ p : BinField 2 × BinField 2, mat417 0 p = concatLogical 2 ![p.2, p.1]) ∧
      ∀ f : BinField 2 × BinField 2 → BinField 2,
        f ∈ stabSpace (mat417 (F := BinField 2)) 1 ↔ (fun P : Fin 2 → BinField 2 => f (P 1, P 0)) ∈ concatStab 2 := by sorry

end GongMSD
