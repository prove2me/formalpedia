-- Prove2me | Theorems.hex_71.hex_06.Thm_GlobalTheory_FiniteAdelicPoints_sum_prod_apply
-- name    : GlobalTheory.FiniteAdelicPoints.sum_prod_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:53:26.938081+00:00
-- url     : https://prove2.me/theorems/7106bd81-d779-5802-9241-73c438d59da9
-- title:
--   Finite Adelic Points: sum prod apply
-- statement:
--   The Finite Adelic Points construction uses the sum prod apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFunctionalPure.lean#L37-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFunctionalPure.lean#L37-L73

import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_0b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFunctionalPure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter
open GlobalTheory GlobalTheory.FiniteAdelicPoints

theorem GlobalTheory.FiniteAdelicPoints.sum_prod_apply {ι P : Type} {X : P → Type} [∀ v, Nonempty (X v)] (s : Finset ι) (φ : ι → ∀ v, X v → ℂ)
    (l : ∀ v, (X v → ℂ) →ₗ[ℂ] ℂ) (T : Finset P) :
    ∀ c : ι → ℂ, (∀ y : ∀ v, X v, ∑ i ∈ s, c i * ∏ v ∈ T, φ i v (y v) = 0) →
      ∑ i ∈ s, c i * ∏ v ∈ T, l v (φ i v) = 0 := by sorry
