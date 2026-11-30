-- Prove2me | Theorems.hex_a3.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_coeff_eq
-- name    : ReciprocityTheory.ChartRestriction.G.I2.tof_coeff_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:27:19.284404+00:00
-- url     : https://prove2.me/theorems/a3cb5773-289b-5d11-bf37-557eff0707c4
-- title:
--   I2: tof coeff eq
-- statement:
--   The I2 construction uses the tof coeff eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TofTorMkCIsQuotientMap.lean#L135-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/TofTorMkCIsQuotientMap.lean#L135-L155

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex UnitAddTorus Topology
noncomputable section
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_9
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_10
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_12

theorem ReciprocityTheory.ChartRestriction.G.I2.tof_coeff_eq {d : ℕ} (f : C(UnitAddTorus (Fin d), ℂ)) (F : (Fin d → ℝ) → ℂ)
    (hfx : ∀ y, f (tof_torMk d y) = F y) (n : Fin d → ℤ) :
    mFourierCoeff f n = ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1},
      cexp (-(2 * Real.pi * I * ∑ i, (n i : ℂ) * x i)) * F x := by sorry
