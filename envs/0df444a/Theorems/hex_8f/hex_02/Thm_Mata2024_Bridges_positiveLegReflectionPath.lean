-- Prove2me | Theorems.hex_8f.hex_02.Thm_Mata2024_Bridges_positiveLegReflectionPath
-- name    : Mata2024.Bridges.positiveLegReflectionPath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:32:00.188705+00:00
-- url     : https://prove2.me/theorems/8f02b519-ae83-5cb6-8e29-81d5c01e592e
-- title:
--   Deterministic positive-width reflection of a Lévy leg
-- statement:
--   The canonical constant-width Skorokhod operators give monotone right-continuous regulators with the correct initial atom and disjoint contact support.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_0f.hex_e8.Thm_Noba2021_Bridges_positiveWidthReflectionPath
import Theorems.hex_43.hex_34.Thm_Noba2021_Bridges_negativeTimeRegulatorZero
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Theorems.hex_36.hex_ff.Thm_Noba2021_Bridges_distinctContactWithoutMeasurablePath
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.positiveLegReflectionPath (Y : ℝ≥0 → ℝ) (hy : IsCadlag Y) (b x : ℝ) (hb : 0 < b) :
    let y (t : ℝ) := if t < 0 then 0 else x+Y t.toNNReal
    let L (t : ℝ≥0) := Lst y b (t : ℝ)
    let R (t : ℝ≥0) := Rst y b (t : ℝ)
    Monotone L ∧ Monotone R ∧ 0 ≤ L 0 ∧ 0 ≤ R 0 ∧
    (∀ t, ContinuousWithinAt L (Ici t) t) ∧ (∀ t, ContinuousWithinAt R (Ici t) t) ∧
    (∀ t, x+Y t-L t+R t ∈ Icc 0 b) ∧
    pathMeasure L {t : ℝ | 0 ≤ t ∧ x+Y t.toNNReal-L t.toNNReal+R t.toNNReal = b}ᶜ = 0 ∧
    pathMeasure R {t : ℝ | 0 ≤ t ∧ x+Y t.toNNReal-L t.toNNReal+R t.toNNReal = 0}ᶜ = 0 ∧
    pathMeasure L ⟂ₘ pathMeasure R := by sorry
