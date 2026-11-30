-- Prove2me | Theorems.hex_73.hex_23.Thm_UpperTheory_Lit_HoweDuality_partStable
-- name    : UpperTheory.Lit.HoweDuality.partStable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:38:16.179962+00:00
-- url     : https://prove2.me/theorems/73236675-fa17-497e-95f4-b8de11e13f5b
-- title:
--   Howe Duality: part Stable
-- statement:
--   The Howe Duality construction uses the part Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/PartStable.lean#L6-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/HoweDuality/PartStable.lean#L6-L41

import Mathlib
import Definitions.hex_13.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_FactorApply
import Definitions.hex_fa.hex_00.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_PartStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open UpperTheory.Lit.HoweDuality

theorem UpperTheory.Lit.HoweDuality.partStable :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {M₀ : Type} [AddCommGroup M₀] [Module ℂ M₀] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] (i : ι) (K : Submodule ℂ (M i)), (∀ g : Module.End ℂ M₀, ∀ t ∈ part M₀ i K, TensorProduct.map g LinearMap.id t ∈ part M₀ i K) ∧ (∀ g : Module.End ℂ (M i), (∀ x ∈ K, g x ∈ K) → ∀ t ∈ part M₀ i K, factorOp i g t ∈ part M₀ i K) ∧ ∀ l, l ≠ i → ∀ g : Module.End ℂ (M l), ∀ t ∈ part M₀ i K, factorOp l g t ∈ part M₀ i K := by sorry
