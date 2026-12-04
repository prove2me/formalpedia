-- Prove2me | Theorems.hex_59.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_maj_sum_right
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.maj_sum_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:59:27.37807+00:00
-- url     : https://prove2.me/theorems/599cb909-9fe9-58da-a7cc-5d199e6c2bcf
-- title:
--   Div Passage2: maj sum right
-- statement:
--   The Div Passage2 construction uses the maj sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L307-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L307-L312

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
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}
  (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.maj_sum_right (v : InfinitePlace K) {ι : Type} (s : Finset ι) (f : ι → Fin n → K) (x : Fin n → K) :
    majAt (Pi.basisFun K (Fin n)) X v x (∑ i ∈ s, f i) = ∑ i ∈ s, majAt (Pi.basisFun K (Fin n)) X v x (f i) := by sorry
