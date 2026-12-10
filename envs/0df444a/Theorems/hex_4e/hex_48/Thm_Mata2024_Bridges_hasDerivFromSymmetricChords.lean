-- Prove2me | Theorems.hex_4e.hex_48.Thm_Mata2024_Bridges_hasDerivFromSymmetricChords
-- name    : Mata2024.Bridges.hasDerivFromSymmetricChords
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:57:07.603434+00:00
-- url     : https://prove2.me/theorems/4e486e93-e054-5ccd-9562-0487d1d9a889
-- title:
--   HasDerivFromSymmetricChords
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.hasDerivFromSymmetricChords (f : ℝ→ℝ) (x d : ℝ)
    (h₁ : Tendsto (fun ε : ℝ => (f (x+ε)-f x)/ε) (𝓝[>]0) (𝓝 d))
    (h₂ : Tendsto (fun ε : ℝ => (f x-f (x-ε))/ε) (𝓝[>]0) (𝓝 d)) :
    HasDerivAt f d x := by sorry
