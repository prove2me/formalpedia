-- Prove2me | Theorems.hex_6c.hex_98.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_mem_range_mul
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.mem_range_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:58:01.038143+00:00
-- url     : https://prove2.me/theorems/6c981915-9c62-5b85-a311-7a148afc8a59
-- title:
--   Div Passage2: mem range mul
-- statement:
--   The Div Passage2 construction uses the mem range mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L359-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L359-L361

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.mem_range_mul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    (P * Q) *ᵥ x ∈ LinearMap.range P.mulVecLin := by sorry
