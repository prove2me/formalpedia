-- Prove2me | Theorems.hex_86.hex_02.Thm_KLP2012_Bridges_zeroRateProfileDifferentiable
-- name    : KLP2012.Bridges.zeroRateProfileDifferentiable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:51:25.386787+00:00
-- url     : https://prove2.me/theorems/86023d9c-b66c-5eae-a469-1a9bcec014c4
-- title:
--   Continuously differentiable zero-threshold payout with diffuse Lévy density
-- statement:
--   The drift-shifted Lévy process has the same diffuse jump measure and a positive admissible bounded-variation drift. Use the classical differentiability of its scale.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.zeroRateProfileDifferentiable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ q p φ : ℝ) (hδ : Standing X δ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hp : IsRoot X.ψ q p) (hφ : IsRoot (fun θ=>X.ψ θ-δ*θ) q φ)
    (hν : X.ν ≪ volume) :
    ContDiffOn ℝ 1 (refractionValue V W q δ φ 0) (Ioi 0)  := by sorry
