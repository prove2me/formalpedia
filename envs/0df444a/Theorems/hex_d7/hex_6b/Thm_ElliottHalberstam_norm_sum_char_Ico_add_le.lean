-- Prove2me | Theorems.hex_d7.hex_6b.Thm_ElliottHalberstam_norm_sum_char_Ico_add_le
-- name    : ElliottHalberstam.norm_sum_char_Ico_add_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:37:32.640068+00:00
-- url     : https://prove2.me/theorems/d76ba7c6-5540-5b46-839d-f49af5b4b050
-- title:
--   A non-principal character summed over an interval is at most q
-- statement:
--   For a non-principal Dirichlet character $\chi$ modulo $q$ and $a, L \in \mathbb{N}$,
--   $$\Big|\sum_{n=a}^{a+L-1} \chi(n)\Big| \le q .$$
--
--   _Role:_ the trivial (Pólya–Vinogradov-free) bound for character sums used in the type I estimates.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/CharacterSums.lean#L46-L62

import Mathlib

open Finset
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_sum_char_Ico_add_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a L : ℕ) :
    ‖∑ n ∈ Ico a (a + L), χ (n : ZMod q)‖ ≤ q := by sorry
