-- Prove2me | Theorems.hex_9d.hex_98.Thm_Noba2018_Periodic_deterministicDriftRoot
-- name    : Noba2018.Periodic.deterministicDriftRoot
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:14:46.787572+00:00
-- url     : https://prove2.me/theorems/9d983579-2010-5ec7-aeb1-2b61a926184b
-- title:
--   Laplace root of positive deterministic drift
-- statement:
--   Reduce the Laplace exponent to a linear function and identify its unique positive root.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.deterministicDriftRoot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (p : ℝ) (hp : 0 < p)
    (hc : 0 < L.c) (hσ : L.σ = 0) (hν : L.ν = 0) :
    phi L p = p/L.c ∧ L.ψ (phi L p) = p := by sorry
