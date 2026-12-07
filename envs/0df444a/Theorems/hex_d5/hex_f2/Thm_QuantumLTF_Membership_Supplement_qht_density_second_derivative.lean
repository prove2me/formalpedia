-- Prove2me | Theorems.hex_d5.hex_f2.Thm_QuantumLTF_Membership_Supplement_qht_density_second_derivative
-- name    : QuantumLTF.Membership.Supplement.qht_density_second_derivative
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T17:24:47.995483+00:00
-- url     : https://prove2.me/theorems/d5f21e43-e664-5686-8675-305f50d2b2c6
-- title:
--   Second-derivative integral of a squared Hermite wave
-- statement:
--   For every nonnegative integer $k$, the square of the normalized Gaussian Hermite wave has integral one. Its second derivative is continuous and absolutely integrable, with absolute integral at most $16(k+2)$. This bound allows midpoint quadrature at a spacing depending on both the grid size and the degree.
-- source:
--   Hermite sampling for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
open MeasureTheory

theorem QuantumLTF.Membership.Supplement.qht_density_second_derivative (k : ℕ) :
    ∃ (df ddf : ℝ → ℝ),
      (∀ x, HasDerivAt (fun t => (section5_hermite_wave k t)^2) (df x) x) ∧
      (∀ x, HasDerivAt df (ddf x) x) ∧ Continuous ddf ∧
      Integrable (fun x => |ddf x|) ∧
      (∫ x, |ddf x|) ≤ 16*((k : ℝ)+2) ∧
      (∫ x, (section5_hermite_wave k x)^2) = 1 := by sorry
