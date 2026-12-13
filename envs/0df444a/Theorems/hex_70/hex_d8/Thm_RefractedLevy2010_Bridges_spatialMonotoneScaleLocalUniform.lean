-- Prove2me | Theorems.hex_70.hex_d8.Thm_RefractedLevy2010_Bridges_spatialMonotoneScaleLocalUniform
-- name    : RefractedLevy2010.Bridges.spatialMonotoneScaleLocalUniform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:41:47.734484+00:00
-- url     : https://prove2.me/theorems/70d80543-d68c-5d41-8dac-48c722bac659
-- title:
--   Uniform-on-compact convergence from spatial monotonicity and continuous pointwise limits
-- statement:
--   Monotonicity in the spatial variable squeezes approximation errors between two nearby endpoints; continuity and compactness make the bound uniform.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter
open scoped Topology

theorem RefractedLevy2010.Bridges.spatialMonotoneScaleLocalUniform (F : ℕ → ℝ → ℝ) (W : ℝ → ℝ)
    (hc : ContinuousOn W (Ici 0))
    (hm : ∀ n, MonotoneOn (F n) (Ici 0))
    (hp : ∀ x ≥ 0, Tendsto (fun n => F n x) atTop (𝓝 (W x))) :
    ∀ K : Set ℝ, K ⊆ Ici 0 → IsCompact K → TendstoUniformlyOn F W atTop K  := by sorry
