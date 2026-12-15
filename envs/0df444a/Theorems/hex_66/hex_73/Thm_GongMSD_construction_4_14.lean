-- Prove2me | Theorems.hex_66.hex_73.Thm_GongMSD_construction_4_14
-- name    : GongMSD.construction_4_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:47.32586+00:00
-- url     : https://prove2.me/theorems/6673d654-21e4-5992-b98a-0f246221171a
-- title:
--   Construction 4.14 (corrected: $s\ge2$) — $(2^s+1)C^{s-1}Z\to1C^{s-1}Z$ at distance 3 from projective RS codes
-- statement:
--   For every $s\ge2$, the padded rows $(0\,|\,\mathrm{ev}(x^2))$ (logical), $(1\,|\,\mathrm{ev}(x))$, $(0\,|\,\mathrm{ev}(1))$ over the $2^s+1$ columns (the extra coordinate first, then all points of $\mathbb F_{2^s}$) form an X-generator matrix satisfying Eq. (63) with $k=1$ and Z-distance $3$.
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - correction: the construction for every $s$ → $s\ge2$; reason: as in Construction 4.13 ($s=1$: $C^0Z=Z$ is Clifford); excluded case $s=1$
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.14, p. 31

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.14** (`(2^s + 1) C^{s-1}Z → 1 C^{s-1}Z` at distance `3`; arXiv:2608.09727v1,
p. 31). For every `s ≥ 2`, the projective padding `(0 | ev(x²))` (logical), `(1 | ev(x))`,
`(0 | ev(1))` is an X-generator matrix satisfying Eq. (63) with `k = 1` and Z-distance `3`. -/
theorem construction_4_14 (s : ℕ) (hs : 2 ≤ s) :
    IsXGenerator (mat414 (F := BinField s)) 1 ∧ TwistedSOrth s (mat414 (F := BinField s)) 1 ∧
      zDistance (mat414 (F := BinField s)) 1 = 3 := by sorry

end GongMSD
