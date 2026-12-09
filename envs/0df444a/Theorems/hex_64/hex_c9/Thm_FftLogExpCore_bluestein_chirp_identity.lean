-- Prove2me | Theorems.hex_64.hex_c9.Thm_FftLogExpCore_bluestein_chirp_identity
-- name    : FftLogExpCore.bluestein_chirp_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:53:56.39741+00:00
-- url     : https://prove2.me/theorems/64c90229-42bb-5c1e-a547-09652e4041d6
-- title:
--   Bluestein chirp identity: Theorem 3 (Universal Bluestein Chirp Index Identity):
-- statement:
--   Theorem 3 (Universal Bluestein Chirp Index Identity):
--       For ALL j, k : Int, 2 * j * k = j^2 + k^2 - (j - k)^2 identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FftLogExpCore.bluestein_chirp_identity` from `lean/FftLogExpCore.lean` (`ARR-2026-1BXNNHNTEA8DAB2R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Algebraic and Spectral-Repair Certificates for the 1/2 Logarithmic Exponent of Finite Fourier Transforms", AIRR.SCIENCE record ARR-2026-1BXNNHNTEA8DAB2R, https://airr.science/papers/ARR-2026-1BXNNHNTEA8DAB2R/ (DOI: 10.5281/zenodo.24648113) â€” lean/FftLogExpCore.lean#L53-L59

import Definitions.hex_8c.hex_ba.Def_FftLogExpCore_8DAB2R

open FftLogExpCore

theorem FftLogExpCore.bluestein_chirp_identity (j k : Int) :
    2 * (j * k) = j * j + k * k - (j - k) * (j - k) := by sorry
