-- Prove2me | Theorems.hex_86.hex_c7.Thm_GlobalTheory_Core_AmbTieStep_hAt_eq_dot
-- name    : GlobalTheory.Core.AmbTieStep.hAt_eq_dot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:17.517788+00:00
-- url     : https://prove2.me/theorems/86c75eee-ed81-55c5-a23b-176c2912db60
-- title:
--   Amb Tie Step: h At eq dot
-- statement:
--   The Amb Tie Step construction uses the h At eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TargetMtOfAmbTie.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TargetMtOfAmbTie.lean#L17-L19

import Mathlib
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_e2.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SlopeStep
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_c2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsConjAtOfEmbedding
import Definitions.hex_57.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLatticeMajorantStatement
import Definitions.hex_0e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmLevelHermitianIntegralStatement
import Definitions.hex_1b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TargetMtOfAmbTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Rows Formalism.L2.Indef
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.AmbTieStep
variable {K : Type} [Field K] [NumberField K] [StarRing K]

theorem GlobalTheory.Core.AmbTieStep.hAt_eq_dot {n : ℕ} (H : Matrix (Fin n) (Fin n) K) (v : InfinitePlace K) (x y : Fin n → K) :
    hAt H v x y = star (fun i => v.embedding (x i)) ⬝ᵥ (H.map v.embedding) *ᵥ (fun i => v.embedding (y i)) := by sorry
