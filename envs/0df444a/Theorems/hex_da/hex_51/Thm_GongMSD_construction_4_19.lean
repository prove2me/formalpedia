-- Prove2me | Theorems.hex_da.hex_51.Thm_GongMSD_construction_4_19
-- name    : GongMSD.construction_4_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:47.045068+00:00
-- url     : https://prove2.me/theorems/da51c211-9f96-53b7-a00f-6496a024a1c8
-- title:
--   Construction 4.19 — $16CS\to2CS$ at $d=3$ on $\mathbb A^2(\mathbb F_4)$, maximal
-- statement:
--   For every $\omega\in\mathbb F_4$ with $\omega^2=\omega+1$, on the 16 points of $\mathbb F_4^2$ the rows $\mathrm{ev}(y^3+\omega x^3),\mathrm{ev}(xy)$ (logical) and $\mathrm{ev}(x),\mathrm{ev}(y),\mathrm{ev}(1)$ form an X-generator matrix satisfying Eq. (67) with $k=2$ and Z-distance $3$, and no third logical row can be added.
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - encoding: $\mathbb F_4=\{0,1,\omega,\omega^2\}$, $\omega^2=\omega+1$ → every $\omega\in$ `GaloisField 2 2` with $\omega^2=\omega+1$; reason: the two roots are conjugate; the paper's $\omega$ is one of them
--   - encoding: the printed column order of (73) → columns labelled by $\mathbb F_4^2$; reason: order-free
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.19, p. 34

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.19** (`16CS → 2CS` at `d = 3`; arXiv:2608.09727v1, pp. 34-35). For every
`ω ∈ F_4` with `ω² = ω + 1`, on `F_4²` the rows `ev(y³ + ωx³), ev(xy)` (logical) and
`ev(x), ev(y), ev(1)` form an X-generator matrix satisfying Eq. (67) with `k = 2` and Z-distance `3`,
and no third logical row can be added. -/
theorem construction_4_19 (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    IsXGenerator (mat419 ω) 2 ∧ ThreeOrth (mat419 ω) 2 ∧ zDistance (mat419 ω) 2 = 3 ∧
      ∀ v : BinField 2 × BinField 2 → BinField 2, ¬ ThreeOrth (mat419ext ω v) 3 := by sorry

end GongMSD
