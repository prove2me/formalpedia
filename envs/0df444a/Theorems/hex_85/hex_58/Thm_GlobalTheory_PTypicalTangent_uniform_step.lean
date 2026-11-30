-- Prove2me | Theorems.hex_85.hex_58.Thm_GlobalTheory_PTypicalTangent_uniform_step
-- name    : GlobalTheory.PTypicalTangent.uniform_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:49:18.394355+00:00
-- url     : https://prove2.me/theorems/8558bb78-3b2d-4c5a-8dc3-08d55f6b2542
-- title:
--   PTypical Tangent: uniform step
-- statement:
--   The PTypical Tangent construction uses the uniform step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPTypicalTangent.lean#L198-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsPTypicalTangent.lean#L198-L211

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}

theorem GlobalTheory.PTypicalTangent.uniform_step [IsAlgClosed C] [CharZero C] (G : LogFGL v d) {p : ℕ} (hp : p.Prime)
    (hvp : v (p : C) = 1) (n : ℕ) (ga : {g : Fin d → PowerSeries C // IsCurve v g}) :
    ∃ s : {g : Fin d → PowerSeries C // IsCurve v g},
      (∀ a m, m < max n 2 → PowerSeries.coeff m (s.1 a) = PowerSeries.coeff m (ga.1 a)) ∧
      ∀ a m, PowerSeries.coeff m (G.lgCurve s.1 a) =
        if 2 ≤ n ∧ ¬ p ∣ n ∧ n ∣ m then 0 else PowerSeries.coeff m (G.lgCurve ga.1 a) := by sorry
