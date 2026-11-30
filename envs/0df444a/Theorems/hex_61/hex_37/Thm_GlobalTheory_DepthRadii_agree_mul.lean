-- Prove2me | Theorems.hex_61.hex_37.Thm_GlobalTheory_DepthRadii_agree_mul
-- name    : GlobalTheory.DepthRadii.agree_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:43:35.955188+00:00
-- url     : https://prove2.me/theorems/61377c94-adb0-5a47-a948-d28af0413cbe
-- title:
--   Depth Radii: agree mul
-- statement:
--   The Depth Radii construction uses the agree mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSolutionOrdGeRadius.lean#L59-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSolutionOrdGeRadius.lean#L59-L79

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthRadii
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {M : ℕ} {ρ : Fin M → ℝ}

theorem GlobalTheory.DepthRadii.agree_mul {D : ℕ} {g g' h h' : MvPowerSeries (Fin M) C} (hg0 : constantCoeff g = 0)
    (hg0' : constantCoeff g' = 0) (hh0 : constantCoeff h = 0) (hh0' : constantCoeff h' = 0)
    (hg : Agree D g g') (hh : Agree D h h') : Agree (D + 1) (g * h) (g' * h') := by sorry
