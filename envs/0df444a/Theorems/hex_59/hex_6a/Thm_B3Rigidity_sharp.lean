-- Prove2me | Theorems.hex_59.hex_6a.Thm_B3Rigidity_sharp
-- name    : B3Rigidity.sharp
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T08:16:32.952239+00:00
-- url     : https://prove2.me/theorems/596a061c-bbc9-5bf6-82dc-3d3b592888e5
-- title:
--   The sumset gap for B3 sets is sharp
-- statement:
--   Let $A \subseteq \mathbb{Z}$ be a finite $B_3$ set of size $n \ge 3$. Then there is a set $B$ of size $n$, not a translate of $A$, with $|A + B| = n(n+1)/2 + n - 2$. (Replace one element $b$ of $A$ by its reflection $2a - b$ in another element $a$.)
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *A sharp sumset gap for B₃ sets* (2026). We found no earlier statement of the gap theorem in the literature; priority has not been established.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), A sharp sumset gap for B3 sets, 2026

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.hex_7b.hex_44.Def_B3Rigidity

open Finset Pointwise

theorem B3Rigidity.sharp {A : Finset ℤ} (h : B3Rigidity.IsB3 A) (ha : 3 ≤ #A) :
    ∃ B : Finset ℤ, #B = #A ∧ (∀ t : ℤ, B ≠ A + {t}) ∧
      #(A + B) = #A * (#A + 1) / 2 + #A - 2 := by sorry
