-- Prove2me | Theorems.hex_bb.hex_f8.Thm_Noba2021_Bridges_shiftedBarrierPolicy
-- name    : Noba2021.Bridges.shiftedBarrierPolicy
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:03:11.370339+00:00
-- url     : https://prove2.me/theorems/bbf8ce1f-256a-5448-8f27-c0861e1d311d
-- title:
--   Initial lump payments preserve the selected barrier rule
-- statement:
--   A starting reserve outside the band is reduced to a boundary reserve by its initial lump cash with all later reserves unchanged.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_63.hex_ec.Thm_Noba2021_Bridges_initialAtomPolicyShift
import Theorems.hex_f2.hex_38.Thm_Noba2021_Bridges_addInitialAtomSingular
import Theorems.hex_d2.hex_51.Thm_Noba2021_Bridges_barrierTimeZeroClip
import Theorems.hex_3a.hex_40.Thm_Noba2021_Bridges_initialRegulatorAtom
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.shiftedBarrierPolicy {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a x z l r : ℝ)
    (hz : z ∈ Icc 0 a) (hl : 0 ≤ l) (hr : 0 ≤ r) (hx : x-z=l-r)
    (hU : 0 < l → z=a) (hD : 0 < r → z=0) (h0 : l=0 ∨ r=0)
    (π : Policy Ω) (hπ : IsBarrier M a z π) :
    IsBarrier M a x ⟨fun t ω => π.L t ω+l, fun t ω => π.R t ω+r⟩ := by sorry
