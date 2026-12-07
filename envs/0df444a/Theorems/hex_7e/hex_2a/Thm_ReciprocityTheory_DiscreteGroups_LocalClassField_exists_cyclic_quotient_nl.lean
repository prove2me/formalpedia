-- Prove2me | Theorems.hex_7e.hex_2a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_exists_cyclic_quotient_nl
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.exists_cyclic_quotient_nl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:27.45393+00:00
-- url     : https://prove2.me/theorems/7e2a4c65-91a4-578d-8e07-12ee1842ad30
-- title:
--   Local Class Field: exists cyclic quotient nl
-- statement:
--   The Local Class Field construction uses the exists cyclic quotient nl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormLimit.lean#L228-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/NormLimit.lean#L228-L252

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
import Definitions.hex_07.hex_57.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PairKEqZeroOfMemNormGrp
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_d6.hex_42.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_NormLimit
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
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.exists_cyclic_quotient_nl {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] [Nontrivial G] :
    ∃ (H : Subgroup G) (s : G), H.Normal ∧ H ≠ ⊤ ∧ ∀ g : G, ∃ k : ℤ, (s ^ k)⁻¹ * g ∈ H := by sorry
