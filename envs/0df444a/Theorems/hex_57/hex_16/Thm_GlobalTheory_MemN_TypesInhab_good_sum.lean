-- Prove2me | Theorems.hex_57.hex_16.Thm_GlobalTheory_MemN_TypesInhab_good_sum
-- name    : GlobalTheory.MemN.TypesInhab.good_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:05:39.963611+00:00
-- url     : https://prove2.me/theorems/571680a7-82fe-5751-9d9c-833e5986cdff
-- title:
--   Types Inhab: good sum
-- statement:
--   The Types Inhab construction uses the good sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L114-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L114-L146

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_c1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharpoly
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.TypesInhab
open Classical

theorem GlobalTheory.MemN.TypesInhab.good_sum {I : Type} [Fintype I] {Γ : I → Type} [∀ i, Group (Γ i)] [∀ i, Finite (Γ i)]
    {P : I → Type} [∀ i, Finite (P i)] (E : ∀ i, P i → MonoidAlgebra ℂ (Γ i)) (good : (∀ i, P i) → Prop)
    (e : MonoidAlgebra ℂ (∀ i, Γ i))
    (he : ∀ g, e.coeff g = ∑ᶠ a, if good a then ∏ i, (E i (a i)).coeff (g i) else 0)
    (h1 : ∀ i p, E i p * E i p = E i p) (h2 : ∀ i p a, E i p * a = a * E i p)
    (h3 : ∀ i p q, p ≠ q → E i p * E i q = 0) :
    e ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (∀ i, Γ i)) ∧
      ∀ a : ∀ i, P i, e * ten (fun i => E i (a i)) = if good a then ten (fun i => E i (a i)) else 0 := by sorry
