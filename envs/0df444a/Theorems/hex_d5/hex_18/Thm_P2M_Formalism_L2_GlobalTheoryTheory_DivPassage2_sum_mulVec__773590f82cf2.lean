-- Prove2me | Theorems.hex_d5.hex_18.Thm_P2M_Formalism_L2_GlobalTheoryTheory_DivPassage2_sum_mulVec__773590f82cf2
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_DivPassage2_sum_mulVec__773590f82cf2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:59:44.893689+00:00
-- url     : https://prove2.me/theorems/d518bdf1-816c-5d3e-b319-232be0d8cf9e
-- title:
--   P2 M Formalism L2 Global Theory Theory Div Passage2 sum mul Vec  773590f82cf2: P2 M Formalism L2 Global Theory Theory Div Passage2 sum mul Vec  773590f82cf2
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Div Passage2 sum mul Vec  773590f82cf2 construction uses the P2 M Formalism L2 Global Theory Theory Div Passage2 sum mul Vec  773590f82cf2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L49-L54

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
variable {K : Type} [Field K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}

theorem P2M_Formalism_L2_GlobalTheoryTheory_DivPassage2_sum_mulVec__773590f82cf2 {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    (∑ i ∈ s, M i) *ᵥ x = ∑ i ∈ s, M i *ᵥ x := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«DivPassage2».«sum_mulVec'» := P2M_Formalism_L2_GlobalTheoryTheory_DivPassage2_sum_mulVec__773590f82cf2
