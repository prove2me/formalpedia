-- Prove2me | Theorems.hex_a2.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_tmat_adj
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.tmat_adj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:59:23.825412+00:00
-- url     : https://prove2.me/theorems/a26f7dbb-0e81-5a55-8f0d-640b968472d0
-- title:
--   Div Passage2: tmat adj
-- statement:
--   The Div Passage2 construction uses the tmat adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L200-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L200-L207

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

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.tmat_adj (hX : ∀ v, IsUnit (X v).det) (v : InfinitePlace K) (M N : Matrix (Fin n) (Fin n) K)
    (h : ∀ x y, majAt (Pi.basisFun K (Fin n)) X v (M *ᵥ x) y = majAt (Pi.basisFun K (Fin n)) X v x (N *ᵥ y)) :
    (tmat X v M)ᴴ = tmat X v N := by sorry
