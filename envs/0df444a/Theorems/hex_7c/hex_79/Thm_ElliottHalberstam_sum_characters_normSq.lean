-- Prove2me | Theorems.hex_7c.hex_79.Thm_ElliottHalberstam_sum_characters_normSq
-- name    : ElliottHalberstam.sum_characters_normSq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:36:16.025215+00:00
-- url     : https://prove2.me/theorems/7c790dad-bb4c-585d-95f1-e8ec8180968c
-- title:
--   Σ_χ |Σ_j χ(j) U(j)|² = φ(q) Σ_{j unit} |U(j)|²
-- statement:
--   For $U : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$,
--   $$\sum_{\chi \bmod q}\Big|\sum_{j \in \mathbb{Z}/q} \chi(j)\,U(j)\Big|^2 = \varphi(q)\sum_{j \in (\mathbb{Z}/q)^\times} |U(j)|^2 .$$
--
--   _Role:_ Parseval for characters, used to bound the contribution of one modulus in the large sieve.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieveCharacters.lean#L211-L237

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.sum_characters_normSq (U : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ j : ZMod q, χ j * U j‖ ^ 2 =
      q.totient * ∑ j : ZMod q with IsUnit j, ‖U j‖ ^ 2 := by sorry
