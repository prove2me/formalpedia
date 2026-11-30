-- Prove2me | Theorems.hex_9f.hex_95.Thm_GlobalTheory_IdemCompare_val_pow_le
-- name    : GlobalTheory.IdemCompare.val_pow_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:39:53.73186+00:00
-- url     : https://prove2.me/theorems/9f954c17-2539-416b-91e1-7a56978c1f6e
-- title:
--   Idem Compare: val pow le
-- statement:
--   The Idem Compare construction uses the val pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L201-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L201-L221

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]

theorem GlobalTheory.IdemCompare.val_pow_le (O : ValuationSubring C) (τ : E →+* C) (I : Ideal (𝓞 E)) (u : O.ValueGroup)
    (h : ∀ x ∈ I, O.valuation (τ (x : E)) * u ≤ 1) (n : ℕ) :
    ∀ z ∈ I ^ n, O.valuation (τ (z : E)) * u ^ n ≤ 1 := by sorry
