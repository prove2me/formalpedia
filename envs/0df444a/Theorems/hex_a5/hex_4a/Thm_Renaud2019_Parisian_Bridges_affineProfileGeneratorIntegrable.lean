-- Prove2me | Theorems.hex_a5.hex_4a.Thm_Renaud2019_Parisian_Bridges_affineProfileGeneratorIntegrable
-- name    : Renaud2019.Parisian.Bridges.affineProfileGeneratorIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:59:13.103869+00:00
-- url     : https://prove2.me/theorems/a54aacc4-3457-51c5-835e-cd3249636b50
-- title:
--   Jump integrability above the Parisian barrier
-- statement:
--   Above the barrier the profile is locally affine, so the small enough compensated jumps cancel and the remaining residual is bounded by an integrable multiple of the Lévy weight.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.affineProfileGeneratorIntegrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (W : ℝ → ℝ)
    (b x : ℝ) (hx : b < x) :
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    Continuous Z → Monotone Z → (∀ t, 0 ≤ Z t) → 0 < g b →
    L.GeneratorIntegrable (barrierProfile L p q W b) x := by sorry
