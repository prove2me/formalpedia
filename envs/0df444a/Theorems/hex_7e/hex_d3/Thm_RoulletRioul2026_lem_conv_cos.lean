-- Prove2me | Theorems.hex_7e.hex_d3.Thm_RoulletRioul2026_lem_conv_cos
-- name    : RoulletRioul2026.lem_conv_cos
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T17:27:54.563883+00:00
-- url     : https://prove2.me/theorems/7ed39aaf-ee85-54b4-a4bd-a461c96c0671
-- title:
--   Lemma 4: convolution of two cosine perturbations
-- statement:
--   A cos(2 pi j / 3 + theta) * B cos(2 pi j / 3 + psi) = (3/2) A B cos(2 pi j / 3 + theta + psi) on Z_3.
-- source:
--   A. Roullet and O. Rioul, A Disproof of the Jog-Anantharam Conjecture on Mrs. Gerber's Lemma, arXiv:2612.21934 (2026), Lemma 4

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

namespace RoulletRioul2026

open Real Set Filter Topology

theorem lem_conv_cos (A B θ ψ : ℝ) :
    conv (cosPert A θ) (cosPert B ψ) = cosPert (3 / 2 * A * B) (θ + ψ) := by
  sorry

end RoulletRioul2026
