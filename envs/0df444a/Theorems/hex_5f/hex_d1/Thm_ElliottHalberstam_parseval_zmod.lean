-- Prove2me | Theorems.hex_5f.hex_d1.Thm_ElliottHalberstam_parseval_zmod
-- name    : ElliottHalberstam.parseval_zmod
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:35:21.123203+00:00
-- url     : https://prove2.me/theorems/5fd1e7cd-8e1a-5afb-8b40-173a1527da18
-- title:
--   Parseval's identity for the discrete Fourier transform on ℤ/qℤ
-- statement:
--   For $\Phi : \mathbb{Z}/q\mathbb{Z} \to \mathbb{C}$,
--   $$\sum_{k \in \mathbb{Z}/q}\Big|\sum_{j \in \mathbb{Z}/q} e\Big(-\frac{jk}{q}\Big)\Phi(j)\Big|^2 = q \sum_{j \in \mathbb{Z}/q} |\Phi(j)|^2,$$
--   where $e(-jk/q)$ is Mathlib's standard additive character `ZMod.stdAddChar (-(j*k))`.
--
--   _Role:_ used for the decoupling of bilinear sums.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieveCharacters.lean#L118-L146

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.parseval_zmod (Φ : ZMod q → ℂ) :
    ∑ k : ZMod q, ‖∑ j : ZMod q, ZMod.stdAddChar (-(j * k)) * Φ j‖ ^ 2 =
      q * ∑ j : ZMod q, ‖Φ j‖ ^ 2 := by sorry
