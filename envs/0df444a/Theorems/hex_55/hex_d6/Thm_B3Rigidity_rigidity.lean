-- Prove2me | Theorems.hex_55.hex_d6.Thm_B3Rigidity_rigidity
-- name    : B3Rigidity.rigidity
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T08:16:38.615701+00:00
-- url     : https://prove2.me/theorems/55d6c1aa-af87-569f-a342-521b2d9c1b97
-- title:
--   Sumset gap for B3 sets
-- statement:
--   Let $A \subseteq \mathbb{Z}$ be a finite $B_3$ set of size $n \ge 3$ and let $B \subseteq \mathbb{Z}$ have size $n$ and not be a translate of $A$. Then $|A + B| \ge n(n+1)/2 + n - 2$.
--
--   _Role:_ together with `translate_size` and `sharp`, the two smallest values of $|A + B|$ over $n$-element sets $B$ are $n(n+1)/2$ (exactly the translates of $A$) and $n(n+1)/2 + n - 2$.
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *A sharp sumset gap for B₃ sets* (2026). We found no earlier statement of the gap theorem in the literature; priority has not been established.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), A sharp sumset gap for B3 sets, 2026

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.hex_7b.hex_44.Def_B3Rigidity

open Finset Pointwise

theorem B3Rigidity.rigidity {A B : Finset ℤ} (h : B3Rigidity.IsB3 A) (hn : #B = #A) (ha : 3 ≤ #A)
    (hnt : ∀ t : ℤ, B ≠ A + {t}) :
    #A * (#A + 1) / 2 + #A - 2 ≤ #(A + B) := by sorry
