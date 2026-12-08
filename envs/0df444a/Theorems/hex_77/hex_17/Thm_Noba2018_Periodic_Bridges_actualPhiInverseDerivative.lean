-- Prove2me | Theorems.hex_77.hex_17.Thm_Noba2018_Periodic_Bridges_actualPhiInverseDerivative
-- name    : Noba2018.Periodic.Bridges.actualPhiInverseDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:36:48.083376+00:00
-- url     : https://prove2.me/theorems/77172200-88bd-5f7b-87a3-e01da128856c
-- title:
--   Derivative of the actual positive Lévy root
-- statement:
--   Instantiate the inverse derivative proof with the exact Lévy exponent and greatest positive root.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_eb.hex_84.Thm_Noba2018_Periodic_Bridges_positiveRootInverseDerivative
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_8a.hex_4c.Thm_AvramDividend_Classical_avram_ws01e_cr_new_levy_psi_hasDerivAt_positive
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.actualPhiInverseDerivative {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) :
    0 < deriv L.ψ (phi L q) ∧ HasDerivAt (phi L) (1/deriv L.ψ (phi L q)) q := by sorry
