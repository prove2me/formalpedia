-- Prove2me | Theorems.hex_bc.hex_26.Thm_Gratzer2026_lemma41_half
-- name    : Gratzer2026.lemma41_half
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:24:15.280393+00:00
-- url     : https://prove2.me/theorems/bc2672ec-596b-5c64-b43f-5c3ff62559eb
-- title:
--   Lemma 4.1: halving when $c$ subdivides a square
-- statement:
--   If $T=L-\{c\}$ is a sublattice, $a\prec c\prec b$ in $L$ and $a<x<b$ for some $x\ne c$, then $\mathrm{cd}(L)\le\mathrm{cd}(T)/2$.
-- source:
--   G. Grätzer, Which finite lattice extensions preserve congruence density?, arXiv:2612.07935v1 (2026), Lemma 4.1 (second statement)

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

namespace Gratzer2026

theorem lemma41_half {L : Type*} [Lattice L] [Fintype L] (T : Sublattice L) (c : L) (hT : (T : Set L) = {c}ᶜ) {a b x : L} (hac : a ⋖ c) (hcb : c ⋖ b) (hxc : x ≠ c)
    (hax : a < x) (hxb : x < b) : cd L ≤ cd T / 2 := by sorry

end Gratzer2026
