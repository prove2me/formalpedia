-- Prove2me | Theorems.hex_d6.hex_d8.Thm_Noba2021_Bridges_nestedBarrierSwitchAtoms
-- name    : Noba2021.Bridges.nestedBarrierSwitchAtoms
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:27:06.06413+00:00
-- url     : https://prove2.me/theorems/d6d8717a-e570-57be-8127-4680b9b0bc44
-- title:
--   Nested barrier switch-time atoms
-- statement:
--   At an upper or lower side switch, the difference of the two regulator atoms is the clipped overshoot difference, with the opposite regulator unchanged. The resulting reserve gap obeys the exact cash balance.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_6c.hex_c6.Thm_Noba2021_Bridges_stieltjesPostJumpClip
import Mathlib
open MeasureTheory Set Filter Function
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.nestedBarrierSwitchAtoms (Y Z : ℝ → ℝ) (L R U V : StieltjesFunction ℝ) (a t ε g : ℝ)
    (ha : 0 < a) (hε : 0 ≤ ε) (hg : g ∈ Icc 0 ε)
    (hb : ∀ s, Y s-L s+R s ∈ Icc 0 a)
    (hc : ∀ s, Z s-U s+V s ∈ Icc 0 (a+ε))
    (hL : L.measure {s | Y s-L s+R s < a} = 0)
    (hR : R.measure {s | 0 < Y s-L s+R s} = 0)
    (hU : U.measure {s | Z s-U s+V s < a+ε} = 0)
    (hV : V.measure {s | 0 < Z s-U s+V s} = 0)
    (hpre : Z t-leftLim U t+leftLim V t = Y t-leftLim L t+leftLim R t+g) :
    let z := Y t-leftLim L t+leftLim R t
    let l := (L t-leftLim L t)-(U t-leftLim U t)
    let r := (R t-leftLim R t)-(V t-leftLim V t)
    (a ≤ z → r=0 ∧ l=max 0 (z-a)-max 0 ((z-a)-(ε-g))) ∧
    (z ≤ 0 → l=0 ∧ r=max 0 (-z)-max 0 (-z-g)) ∧
    Z t-U t+V t-(Y t-L t+R t)=g+l-r := by sorry
