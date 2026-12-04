-- Prove2me | Theorems.hex_4b.hex_6f.Thm_LefebvreLemmas_comb_tournament_exists_king
-- name    : LefebvreLemmas.comb_tournament_exists_king
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:26.75848+00:00
-- url     : https://prove2.me/theorems/4b6f39b1-acb3-5aca-83ac-2b0a80a7dbdb
-- title:
--   Tournament king
-- statement:
--   In every tournament on $n \ge 1$ vertices there is a vertex $k$ (a king) such that every other vertex $v$ is beaten by $k$ or by some $w$ beaten by $k$; any vertex of maximum out-degree works.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore
--   Classical: H. G. Landau, On dominance relations and the structure of animal societies III, Bull. Math. Biophys. 15 (1953).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_tournament_exists_king (n : ℕ) (hn : 0 < n) (T : Fin n → Fin n → Prop) [DecidableRel T]
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u) (hanti : ∀ u v, T u v → ¬ T v u) :
    ∃ k, ∀ v, v ≠ k → T k v ∨ ∃ w, T k w ∧ T w v := by sorry
end LefebvreLemmas
