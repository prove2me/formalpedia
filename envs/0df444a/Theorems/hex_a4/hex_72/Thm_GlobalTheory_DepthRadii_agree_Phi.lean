-- Prove2me | Theorems.hex_a4.hex_72.Thm_GlobalTheory_DepthRadii_agree_Phi
-- name    : GlobalTheory.DepthRadii.agree_Phi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:00:30.23627+00:00
-- url     : https://prove2.me/theorems/a47229f7-8f68-4078-9925-caa839f9bd7c
-- title:
--   Depth Radii: agree Phi
-- statement:
--   The Depth Radii construction uses the agree Phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSolutionOrdGeRadius.lean#L273-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSolutionOrdGeRadius.lean#L273-L285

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
variable {C : Type} [Field C] {d M : ℕ}
variable {p : ℕ} {c : Fin d → ℕ → Fin d → C} {z : Fin d → MvPowerSeries (Fin M) C}
  (hp : 3 ≤ p) (hc0 : ∀ a, c a 0 = Pi.single a 1)
  (hz : ∀ b (α : Fin M →₀ ℕ), Finsupp.degree α ≠ 1 → coeff α (z b) = 0)
include hc0 hz
include hp

theorem GlobalTheory.DepthRadii.agree_Phi {D : ℕ} {s s' : Fin d → MvPowerSeries (Fin M) C}
    (hs : ∀ b, constantCoeff (s b) = 0) (hs' : ∀ b, constantCoeff (s' b) = 0)
    (h : ∀ b, Agree D (s b) (s' b)) (b : Fin d) :
    Agree (D + 1) (Phi p c z s b) (Phi p c z s' b) := by sorry
