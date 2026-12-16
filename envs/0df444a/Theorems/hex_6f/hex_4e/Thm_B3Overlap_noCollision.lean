-- Prove2me | Theorems.hex_6f.hex_4e.Thm_B3Overlap_noCollision
-- name    : B3Overlap.noCollision
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T12:34:16.609068+00:00
-- url     : https://prove2.me/theorems/6f4e8968-fc18-55a1-8758-a90411b7bdb6
-- title:
--   No repeated sums when every translate meets B at most once
-- statement:
--   Let $A, B \subseteq \mathbb{Z}$ be finite. If every translate $A + t$ contains at most one point of $B$, then all sums $a + b$ are distinct: $|A + B| = |A|\,|B|$. (No B3 hypothesis.)
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *When is the overlap bound sharp?* (2026). We found no prior statement of these results in the literature; the arguments are elementary, so a folklore version may exist. Follow-up to the B3Rigidity results on Prove2Me: [`B3Rigidity.rigidity`](https://prove2.me/theorems/55d6c1aa-af87-569f-a342-521b2d9c1b97) and [`B3Rigidity.sharp`](https://prove2.me/theorems/596a061c-bbc9-5bf6-82dc-3d3b592888e5); the B3 condition is the same definition, `B3Rigidity.IsB3`.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), When is the overlap bound sharp? Translate overlap for B3 sets, 2026

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.hex_7b.hex_44.Def_B3Rigidity
import Definitions.hex_d9.hex_2d.Def_B3Overlap

open Finset Pointwise

theorem B3Overlap.noCollision {A B : Finset ℤ} (hm : ∀ t : ℤ, #(B ∩ (A + {t})) ≤ 1) :
    #(A + B) = #A * #B := by sorry
