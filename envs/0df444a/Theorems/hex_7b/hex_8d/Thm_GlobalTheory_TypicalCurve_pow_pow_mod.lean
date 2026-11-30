-- Prove2me | Theorems.hex_7b.hex_8d.Thm_GlobalTheory_TypicalCurve_pow_pow_mod
-- name    : GlobalTheory.TypicalCurve.pow_pow_mod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:49:42.897249+00:00
-- url     : https://prove2.me/theorems/7b8d14ca-9aa8-4e82-b656-29160e8fd0d0
-- title:
--   Typical Curve: pow pow mod
-- statement:
--   The Typical Curve construction uses the pow pow mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/TypicalCurvesOfTypeOfTypicalTangents.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/TypicalCurvesOfTypeOfTypicalTangents.lean#L13-L24

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TypicalCurvesOfTypeOfTypicalTangents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TypicalCurve
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh ReciprocityTheory.ChartRestriction.G.Sh.PTb
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}

theorem GlobalTheory.TypicalCurve.pow_pow_mod {p h : ℕ} (hp : 0 < p) {ζ : C} (hζ : ζ ^ (p ^ h - 1) = 1) (e : ℕ) :
    ζ ^ (p ^ e) = ζ ^ (p ^ (e % h)) := by sorry
