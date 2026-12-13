-- Prove2me | Theorems.hex_cd.hex_48.Thm_ElliottHalberstam_norm_sum_char_mul_log_le
-- name    : ElliottHalberstam.norm_sum_char_mul_log_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:37:54.956656+00:00
-- url     : https://prove2.me/theorems/cd4862d0-64c0-522f-80a1-9882fe68bc86
-- title:
--   |Σ_{m ≤ Y} χ(m) log m| ≤ q log Y for non-principal χ
-- statement:
--   For a non-principal Dirichlet character $\chi$ modulo $q$ and $Y \in \mathbb{N}$,
--   $$\Big|\sum_{m=1}^{Y} \chi(m)\log m\Big| \le q \log Y .$$
--
--   _Role:_ the bound for the first type I sum of Vaughan's identity.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/CharacterSums.lean#L113-L126

import Mathlib

open Finset
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_sum_char_mul_log_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (Y : ℕ) :
    ‖∑ m ∈ Ico 1 (Y + 1), χ (m : ZMod q) * (Real.log m : ℂ)‖ ≤ q * Real.log Y := by sorry
