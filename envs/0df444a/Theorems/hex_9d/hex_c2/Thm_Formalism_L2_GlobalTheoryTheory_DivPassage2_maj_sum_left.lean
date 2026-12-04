-- Prove2me | Theorems.hex_9d.hex_c2.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_maj_sum_left
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.maj_sum_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:06:29.816276+00:00
-- url     : https://prove2.me/theorems/9dc29730-1dd3-5e6b-83e1-d6e1695801da
-- title:
--   Div Passage2: maj sum left
-- statement:
--   The Div Passage2 construction uses the maj sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L300-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L300-L305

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

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.maj_sum_left (v : InfinitePlace K) {ι : Type} (s : Finset ι) (f : ι → Fin n → K) (y : Fin n → K) :
    majAt (Pi.basisFun K (Fin n)) X v (∑ i ∈ s, f i) y = ∑ i ∈ s, majAt (Pi.basisFun K (Fin n)) X v (f i) y := by sorry
