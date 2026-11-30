-- Prove2me | Theorems.hex_65.hex_ae.Thm_GlobalTheory_T_rightInvariant_mul_eq_finprod_components
-- name    : GlobalTheory.T.rightInvariant_mul_eq_finprod_components
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:34:03.956402+00:00
-- url     : https://prove2.me/theorems/65ae766a-c329-467b-8b95-a05d90958c71
-- title:
--   T: right Invariant mul eq finprod components
-- statement:
--   The T construction uses the right Invariant mul eq finprod components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RightInvariantMulEqFinprodComponentsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RightInvariantMulEqFinprodComponentsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_10.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightInvariantMulEqFinprodComponents
import Mathlib
import Definitions.hex_3a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightInvariantMulEqFinprodComponentsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rightInvariant_mul_eq_finprod_components : ∀ (Γ : Type) [Group Γ] (K : Subgroup Γ) (ι : Type) (c : ι → Γ →* Γ) (a : Γ → ℂ), (∀ g, g ∈ K ↔ ∀ v, c v g ∈ K) → (∀ g, {v | c v g ∉ K}.Finite) → (∀ v g, c v (c v g) = c v g) → (∀ v w g, v ≠ w → c w (c v g) = 1) → (∀ g k, k ∈ K → a (g * k) = a g) → a 1 = 1 → (∀ v g h, c v g = 1 → c v h = h → a (g * h) = a g * a h) → ∀ g, a g = ∏ᶠ v, a (c v g) := by sorry
