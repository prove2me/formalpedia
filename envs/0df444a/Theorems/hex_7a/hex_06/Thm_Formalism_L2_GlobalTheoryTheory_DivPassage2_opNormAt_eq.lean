-- Prove2me | Theorems.hex_7a.hex_06.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_opNormAt_eq
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.opNormAt_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:59:34.049593+00:00
-- url     : https://prove2.me/theorems/7a06f297-f617-5d61-b45b-b97676dc88f5
-- title:
--   Div Passage2: op Norm At eq
-- statement:
--   The Div Passage2 construction uses the op Norm At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L150-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L150-L153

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

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.opNormAt_eq (v : InfinitePlace K) (M : Matrix (Fin n) (Fin n) K) :
    Formalism.HN.opNormAt (Pi.basisFun K (Fin n)) X (Pi.basisFun K (Fin n)) X v M.mulVecLin =
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tmat X v M))‖ := by sorry
