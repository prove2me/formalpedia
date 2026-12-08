-- Prove2me | Theorems.hex_ad.hex_72.Thm_Gratzer2026_case1_square
-- name    : Gratzer2026.case1_square
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:50:38.635682+00:00
-- url     : https://prove2.me/theorems/ad727b79-5dd0-5840-94bd-d9b5c15247e8
-- title:
--   Lemma 4.1, Case 1: the square $a,c,x,b$
-- statement:
--   If every element below $c$ is $\le a$, every element above $c$ is $\ge b$, $a<c<b$ and $a<x<b$ with $x\ne c$, then $c\wedge x=a$ and $c\vee x=b$.
-- source:
--   G. Grätzer, Which finite lattice extensions preserve congruence density?, arXiv:2612.07935v1 (2026), Proof of Lemma 4.1, Case 1

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

namespace Gratzer2026

theorem case1_square {α : Type*} [Lattice α] {a b c x : α} (hlow : ∀ z, z < c → z ≤ a)
    (hup : ∀ z, c < z → b ≤ z) (hac : a < c) (hcb : c < b) (hax : a < x) (hxb : x < b)
    (hxc : x ≠ c) : c ⊓ x = a ∧ c ⊔ x = b := by sorry

end Gratzer2026
