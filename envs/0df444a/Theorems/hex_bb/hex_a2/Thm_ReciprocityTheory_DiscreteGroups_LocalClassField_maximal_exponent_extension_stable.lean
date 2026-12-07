-- Prove2me | Theorems.hex_bb.hex_a2.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_maximal_exponent_extension_stable
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.maximal_exponent_extension_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:45:59.332932+00:00
-- url     : https://prove2.me/theorems/bba2d883-cb1f-5cde-b9f7-1847841ed5b0
-- title:
--   Local Class Field: maximal exponent extension stable
-- statement:
--   The Local Class Field construction uses the maximal exponent extension stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ExistenceB.lean#L65-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/ExistenceB.lean#L65-L86

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_d6.hex_42.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormLimit
import Definitions.hex_81.hex_ee.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormOpen
import Definitions.hex_79.hex_39.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistenceB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.maximal_exponent_extension_stable {K₀ : IntermediateField ℚ_[p] (PadicAlgCl p)} (h₀ : K₀ ≤ K) (hK₀ : ∀ (σ : GK p K₀), ∀ x ∈ K, σ x ∈ K) {n : ℕ}
    (hL : IsAbLK p K L) (hL' : ∀ χ : charGrp (GK p K), TrivOn p K L χ ↔ n • χ = 0) (σ : GK p K₀) (x : PadicAlgCl p)
    (hx : x ∈ L) : σ x ∈ L := by sorry
