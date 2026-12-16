-- Prove2me | Theorems.hex_5c.hex_df.Thm_Liu2026_ip_right_mul
-- name    : Liu2026.ip_right_mul
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:58:07.540631+00:00
-- url     : https://prove2.me/theorems/5cdf49a5-6dd1-5c04-a08f-d5a7e82fe166
-- title:
--   Lemma 4(d): <X h, Z> = <X, Z h^H>
-- statement:
--   For p x 2 complex X, Z and a 2 x 2 complex h, Re tr((X h)^H Z) = Re tr(X^H Z h^H).
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Lemma 4(d)

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem ip_right_mul (p : ℕ) (X Z : Matrix (Fin p) (Fin 2) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ) :
    ip (X * h) Z = ip X (Z * hᴴ) := by
  sorry

end Liu2026
