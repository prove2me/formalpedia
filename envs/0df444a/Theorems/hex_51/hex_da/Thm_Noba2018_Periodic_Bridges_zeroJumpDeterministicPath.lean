-- Prove2me | Theorems.hex_51.hex_da.Thm_Noba2018_Periodic_Bridges_zeroJumpDeterministicPath
-- name    : Noba2018.Periodic.Bridges.zeroJumpDeterministicPath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:05:53.304545+00:00
-- url     : https://prove2.me/theorems/51da7dff-5ac5-5692-b6e0-460dcec84009
-- title:
--   No jumps or Gaussian term gives deterministic drift paths
-- statement:
--   With zero Lévy measure and zero Gaussian coefficient, the entire càdlàg Lévy path equals its linear drift almost surely.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_4e.hex_a7.Thm_AvramDividend_Classical_avram_a21_original_zero_nu_zero_sigma_process_is_deterministic_drift_20261113

open Set Filter MeasureTheory AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.zeroJumpDeterministicPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕)
    (hν : L.ν = 0) (hσ : L.σ = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, L.X t ω = L.c * (t : ℝ) := by sorry
