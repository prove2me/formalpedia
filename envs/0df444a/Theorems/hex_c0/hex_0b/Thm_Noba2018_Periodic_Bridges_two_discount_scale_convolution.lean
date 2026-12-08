-- Prove2me | Theorems.hex_c0.hex_0b.Thm_Noba2018_Periodic_Bridges_two_discount_scale_convolution
-- name    : Noba2018.Periodic.Bridges.two_discount_scale_convolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:01:44.591531+00:00
-- url     : https://prove2.me/theorems/c00b5f0c-babb-5a82-89d0-1c54ed4ed537
-- title:
--   Two-discount scale convolution at every reserve
-- statement:
--   The difference between two discount scales is the discount gap times their one-sided convolution, including the zero and negative reserve cases.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_d3.hex_65.Thm_AvramDividend_Classical_scale_resolvent_convolution_of_scale_integrability
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_30.hex_c9.Thm_AvramDividend_Classical_unbounded_psi_two_discounts_common_tail
import Theorems.hex_14.hex_87.Thm_LoeffenRenaud2010_Bridges_continuous_on_nonnegative_volterra_convolution
import Theorems.hex_b5.hex_46.Thm_Kyprianou_Ch08_StageB_right_origin_add_vanishing_eq
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.two_discount_scale_convolution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V) :
    ∀ x : ℝ, V x-W x = r*convolution W V 0 x := by sorry
