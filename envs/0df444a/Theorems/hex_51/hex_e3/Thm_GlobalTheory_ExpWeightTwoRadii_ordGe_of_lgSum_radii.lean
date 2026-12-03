-- Prove2me | Theorems.hex_51.hex_e3.Thm_GlobalTheory_ExpWeightTwoRadii_ordGe_of_lgSum_radii
-- name    : GlobalTheory.ExpWeightTwoRadii.ordGe_of_lgSum_radii
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T02:26:57.904687+00:00
-- url     : https://prove2.me/theorems/51e323c0-4234-5d1f-b799-8f1585a39dfb
-- title:
--   Exp Weight Two Radii: ord Ge of lg Sum radii
-- statement:
--   The Exp Weight Two Radii construction uses the ord Ge of lg Sum radii property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdGeExpOfLogSumTwoRadii.lean#L72-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdGeExpOfLogSumTwoRadii.lean#L72-L153

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_1c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdGeExpOfLogSumTwoRadii
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.ExpWeightTwoRadii
variable {C : Type} [Field C] {M : ℕ}

theorem GlobalTheory.ExpWeightTwoRadii.ordGe_of_lgSum_radii (v : AddValuation C (WithTop ℝ)) (p : ℕ) (hp : p.Prime)
    {d : ℕ} (good : Fin d → Prop) [DecidablePred good] (c : Fin d → ℕ → Fin d → C)
    (h0 : ∀ a, c a 0 = Pi.single a 1)
    (hc : ∀ a (n : ℕ) b, ((-(n : ℝ) : ℝ) : WithTop ℝ) ≤ v (c a n b))
    (hgood : ∀ a, good a → ∀ (n : ℕ) b, 1 ≤ n → ((1 - (n : ℝ) : ℝ) : WithTop ℝ) ≤ v (c a n b))
    (ρ : Fin M → ℝ) (z t : Fin d → MvPowerSeries (Fin M) C) (r : Fin d → ℝ)
    (hr : ∀ b, r b = if good b then 2 / ((p : ℝ) * (p - 1)) else 2 / ((p : ℝ) - 1))
    (hz : ∀ b, OrdGe v ρ (z b) (r b)) (ht : ∀ b, constantCoeff (t b) = 0)
    (hlg : ∀ b, lgSum p c t b = z b) : ∀ b, OrdGe v ρ (t b) (r b) := by sorry
