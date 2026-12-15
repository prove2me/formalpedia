-- Prove2me | Theorems.hex_56.hex_41.Thm_GongMSD_construction_4_13
-- name    : GongMSD.construction_4_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:43.364675+00:00
-- url     : https://prove2.me/theorems/5641df43-78a9-5407-983a-1591e73ff13c
-- title:
--   Construction 4.13 (corrected: $s\ge2$) — $2^sC^{s-1}Z\to2C^{s-1}Z$ at distance 2 from Reed-Solomon codes
-- statement:
--   For every $s\ge2$, the rows $\mathrm{ev}(x^2),\mathrm{ev}(x)$ (logical) and $\mathrm{ev}(1)$ over all points of $\mathbb F_{2^s}$ form an X-generator matrix satisfying the twisted $s$-orthogonality Eq. (63) with $k=2$ and Z-distance $2$ (so, by the norm criterion, transversal norm gates — $C^{s-1}Z$ up to Paulis — distill $2^s\to2$).
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - correction: the construction for every $s$ → $s\ge2$; reason: for $s=1$, $\mathrm{ev}(x^2)=\mathrm{ev}(x)$ on $\mathbb F_2$ so the matrix is not full rank and $C^0Z=Z$ is Clifford; excluded case $s=1$ only
--   - encoding: evaluation points of the RS code → columns labelled by $\mathbb F_{2^s}$; reason: order-free
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.13, p. 31

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.13** (`2^s C^{s-1}Z → 2 C^{s-1}Z` at distance `2`; arXiv:2608.09727v1, p. 31).
For every `s ≥ 2`, the Reed-Solomon rows `ev(x²), ev(x)` (logical) and `ev(1)` over all points of
`F_{2^s}` form an X-generator matrix satisfying Eq. (63) with `k = 2` and Z-distance `2`. -/
theorem construction_4_13 (s : ℕ) (hs : 2 ≤ s) :
    IsXGenerator (mat413 (F := BinField s)) 2 ∧ TwistedSOrth s (mat413 (F := BinField s)) 2 ∧
      zDistance (mat413 (F := BinField s)) 2 = 2 := by sorry

end GongMSD
