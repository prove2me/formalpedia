-- Prove2me | Theorems.hex_be.hex_d6.Thm_ReciprocityTheory_L2DbarEstimates_C_ae_eq_eqOn
-- name    : ReciprocityTheory.L2DbarEstimates.C.ae_eq_eqOn
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:29:50.061213+00:00
-- url     : https://prove2.me/theorems/bed604cd-fa5c-4d33-81b9-e2483b7d8d4d
-- title:
--   C: ae eq eq On
-- statement:
--   The C construction uses the ae eq eq On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/RegGlue.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/WeakHolomorphy/RegGlue.lean#L8-L11

import Definitions.hex_cc.hex_e6.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_HoloWeakStatement
import Definitions.hex_98.hex_18.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_RegGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.C
open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal

theorem ReciprocityTheory.L2DbarEstimates.C.ae_eq_eqOn {n : ℕ} {Ω : Set (V n)} {U U' : V n → ℂ} (hΩ : IsOpen Ω)
    (hU : ContinuousOn U Ω) (hU' : ContinuousOn U' Ω) (h : U =ᵐ[volume.restrict Ω] U') :
    EqOn U U' Ω := by sorry
