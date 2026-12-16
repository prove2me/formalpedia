-- Prove2me | Theorems.hex_cf.hex_bf.Thm_B3Overlap_second_size_iff
-- name    : B3Overlap.second_size_iff
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T12:34:20.370002+00:00
-- url     : https://prove2.me/theorems/cfbf553e-7ca5-5efb-ad61-af9e4faee54c
-- title:
--   Classification of the second smallest sumset with a B3 set
-- statement:
--   Let $A \subseteq \mathbb{Z}$ be a finite $B_3$ set of size $n \ge 5$ and $B \subseteq \mathbb{Z}$ of size $n$. Then $|A + B| = n(n+1)/2 + n - 2$ (the second smallest value, see `B3Rigidity.rigidity`) if and only if some translate of $B$ is $(A \setminus \{b\}) \cup \{x\}$ with $b \in A$, $x \notin A$ and $x = u + v - w$ for some $u, v, w \in A$ with $v \ne b$.
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *When is the overlap bound sharp?* (2026). We found no prior statement of these results in the literature; the arguments are elementary, so a folklore version may exist. Follow-up to the B3Rigidity results on Prove2Me: [`B3Rigidity.rigidity`](https://prove2.me/theorems/55d6c1aa-af87-569f-a342-521b2d9c1b97) and [`B3Rigidity.sharp`](https://prove2.me/theorems/596a061c-bbc9-5bf6-82dc-3d3b592888e5); the B3 condition is the same definition, `B3Rigidity.IsB3`.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), When is the overlap bound sharp? Translate overlap for B3 sets, 2026

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.hex_7b.hex_44.Def_B3Rigidity
import Definitions.hex_d9.hex_2d.Def_B3Overlap

open Finset Pointwise

theorem B3Overlap.second_size_iff {A B : Finset ℤ} (h : B3Rigidity.IsB3 A) (hn : 5 ≤ #A) (hb : #B = #A) :
    #(A + B) = #A * (#A + 1) / 2 + #A - 2 ↔
      ∃ t : ℤ, ∃ b ∈ A, ∃ x ∉ A, B + {t} = insert x (A.erase b) ∧
        ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A, v ≠ b ∧ x = u + v - w := by sorry
