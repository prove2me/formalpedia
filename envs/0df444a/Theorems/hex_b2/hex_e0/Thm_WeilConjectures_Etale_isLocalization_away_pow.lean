-- Prove2me | Theorems.hex_b2.hex_e0.Thm_WeilConjectures_Etale_isLocalization_away_pow
-- name    : WeilConjectures.Etale.isLocalization_away_pow
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:36.991404+00:00
-- url     : https://prove2.me/theorems/b2e0329e-0728-5e0c-953d-7f431de38905
-- title:
--   Localizing at a power
-- statement:
--   If $T$ is the localization of $R$ at $t$ and $n>0$, then $T$ is also the localization of $R$ at $t^n$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 12.15 (tag 00DK), p. 25. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.isLocalization_away_pow {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] (t : R)
    (n : ℕ) (hn : 0 < n) [IsLocalization.Away t T] : IsLocalization.Away (t ^ n) T := by sorry
