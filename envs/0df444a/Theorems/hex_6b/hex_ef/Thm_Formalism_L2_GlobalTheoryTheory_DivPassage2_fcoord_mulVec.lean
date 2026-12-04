-- Prove2me | Theorems.hex_6b.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_fcoord_mulVec
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.fcoord_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:06:24.823261+00:00
-- url     : https://prove2.me/theorems/6bef3887-f81c-5dd4-92f9-a95e4ce20039
-- title:
--   Div Passage2: fcoord mul Vec
-- statement:
--   The Div Passage2 construction uses the fcoord mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L155-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L155-L161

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ} (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.fcoord_mulVec (hX : ∀ v, IsUnit (X v).det) (v : InfinitePlace K) (M : Matrix (Fin n) (Fin n) K)
    (x : Fin n → K) :
    fcoord (Pi.basisFun K (Fin n)) X v (M *ᵥ x) = tmat X v M *ᵥ fcoord (Pi.basisFun K (Fin n)) X v x := by sorry
