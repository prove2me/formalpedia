-- Prove2me | Theorems.hex_54.hex_c3.Thm_GlobalTheory_T_exists_pos_classSum_eq_mul_invariantForm
-- name    : GlobalTheory.T.exists_pos_classSum_eq_mul_invariantForm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:41.367916+00:00
-- url     : https://prove2.me/theorems/54c350d4-b065-5b48-afec-dca574918a9b
-- title:
--   T: exists pos class Sum eq mul invariant Form
-- statement:
--   The T construction uses the exists pos class Sum eq mul invariant Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ISupIndepOfPairwiseOrthogonalDefiniteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ISupIndepOfPairwiseOrthogonalDefiniteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ISupIndepOfPairwiseOrthogonalDefinite
import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ISupIndepOfPairwiseOrthogonalDefiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_pos_classSum_eq_mul_invariantForm : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ), GlobalTheory.CoefDuty.IsInvForm a β → ∃ B, GlobalTheory.CoefDuty.IsPetersson a B ∧ ∀ (J : Subgroup (GAf L n)) (χ : J →* ℂˣ) (T : Finset (GAf L n)), GlobalTheory.CoefDuty.IsBounded J → (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong L n N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) → GlobalTheory.CoefDuty.IsClassReps J T → ∃ c : ℝ, 0 < c ∧ ∀ f ∈ NG.TypeSp a.ρ J χ, ∀ f' ∈ NG.TypeSp a.ρ J χ, GlobalTheory.CoefDuty.classSum a β J T f f' = (c : ℂ) * B f f' := by sorry
