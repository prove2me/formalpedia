-- Prove2me | Theorems.hex_64.hex_80.Thm_Noba2021_Bridges_section6FromPositiveFiniteSide
-- name    : Noba2021.Bridges.section6FromPositiveFiniteSide
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:04:22.161179+00:00
-- url     : https://prove2.me/theorems/64801718-59bf-5b1e-b65b-141719e38fc5
-- title:
--   Finite negative jumps reduce to the finite positive-jump regularity problem
-- statement:
--   Reflect the Lévy model and exchange the two strict exit payoffs using the change of reserve x ↦ a−x.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_a8.hex_da.Thm_Noba2021_Bridges_reflectedNobaModel
import Theorems.hex_7a.hex_1e.Thm_Noba2021_Bridges_dualExitTransform
import Theorems.hex_56.hex_ab.Thm_Noba2021_Bridges_exitRegularFromC1
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.section6FromPositiveFiniteSide {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0<q) (hbv : ¬ BV M)
    (hfinite : M.ν (Ioi 0)<⊤ ∨ M.ν (Iio 0)<⊤)
    (hPos : ∀ N : Model P F, Base N → ¬ BV N → N.ν (Ioi 0)<⊤ →
      ∀ a>0, ContDiffOn ℝ 1 (phiUp N q a) (Ioo 0 a) ∧
        ContDiffOn ℝ 1 (phiDown N q a) (Ioo 0 a)) :
    ∀ a>0, ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧
      ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) ∧ ExitRegular M q := by sorry
