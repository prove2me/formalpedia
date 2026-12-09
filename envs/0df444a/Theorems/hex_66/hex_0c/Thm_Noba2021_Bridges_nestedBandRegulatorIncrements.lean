-- Prove2me | Theorems.hex_66.hex_0c.Thm_Noba2021_Bridges_nestedBandRegulatorIncrements
-- name    : Noba2021.Bridges.nestedBandRegulatorIncrements
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:24:36.620155+00:00
-- url     : https://prove2.me/theorems/660cd8c3-9473-5606-a9b2-2d95a53eb2e8
-- title:
--   The larger band requires smaller subsequent cash increments
-- statement:
--   Restarting the two coupled paths gives a pointwise regulator increment comparison.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_e4.hex_a3.Thm_Noba2021_Bridges_restartReflectedPath
import Theorems.hex_e1.hex_64.Thm_Noba2021_Bridges_restartDriverPath
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_1a.hex_d8.Thm_Noba2021_Bridges_largerBandRegulatorBound
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.nestedBandRegulatorIncrements (Y : ℝ → ℝ) (a b : ℝ) (hb : 0 < b)
    (hY : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hYl : ∀ t, ∃ l, Tendsto Y (𝓝[<] t) (𝓝 l))
    (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (h1 : ∀ t, Y t-L₁ t+R₁ t ∈ Icc 0 a)
    (h2 : ∀ t, Y t-L₂ t+R₂ t ∈ Icc 0 b)
    (hUs : L₁.measure {t | Y t-L₁ t+R₁ t < a} = 0)
    (hUq : L₂.measure {t | Y t-L₂ t+R₂ t < b} = 0)
    (hLs : R₁.measure {t | 0 < Y t-L₁ t+R₁ t} = 0)
    (hLq : R₂.measure {t | 0 < Y t-L₂ t+R₂ t} = 0)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hgap : (Y s-L₂ s+R₂ s)-(Y s-L₁ s+R₁ s) ∈ Icc 0 (b-a)) :
    L₂ t-L₂ s ≤ L₁ t-L₁ s ∧ R₂ t-R₂ s ≤ R₁ t-R₁ s := by sorry
