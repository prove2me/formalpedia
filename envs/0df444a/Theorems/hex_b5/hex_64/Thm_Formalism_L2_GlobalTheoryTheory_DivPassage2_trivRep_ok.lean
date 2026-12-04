-- Prove2me | Theorems.hex_b5.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_trivRep_ok
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.trivRep_ok
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:58:12.858893+00:00
-- url     : https://prove2.me/theorems/b564ce62-61ee-54f3-8fc8-f318a46aeed5
-- title:
--   Div Passage2: triv Rep ok
-- statement:
--   The Div Passage2 construction uses the triv Rep ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L747-L784
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L747-L784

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
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.trivRep_ok (D : ℕ) (X : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ) (R : Submodule (𝓞 K) (Fin D → K)) :
    (trivRep D X R).GLat ∧ (trivRep D X R).GIso ∧ (trivRep D X R).EsCentral ∧ (trivRep D X R).EsOrth ∧
    (trivRep D X R).EsSum ∧ (trivRep D X R).EsInt ∧ (trivRep D X R).EsAdj ∧
    (trivRep D X R).DimMult (typeProj (trivRep D X R).ρ ⊥ 1) (typeProj (trivRep D X R).ρ ⊥ 1) ∧
    (trivRep D X R).XInj (typeProj (trivRep D X R).ρ ⊥ 1) (typeProj (trivRep D X R).ρ ⊥ 1) ∧
    (trivRep D X R).NsSq := by sorry
