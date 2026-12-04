-- Prove2me | Theorems.hex_a3.hex_23.Thm_GlobalTheory_T_existsReducedBasisBoundedType_of_instance
-- name    : GlobalTheory.T.existsReducedBasisBoundedType_of_instance
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:08:38.969702+00:00
-- url     : https://prove2.me/theorems/a323c3a0-58c5-559d-a9d7-ba3d694fd449
-- title:
--   T: exists Reduced Basis Bounded Type of instance
-- statement:
--   The T construction uses the exists Reduced Basis Bounded Type of instance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsReducedBasisBoundedTypeOfInstanceStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsReducedBasisBoundedTypeOfInstanceStatement.lean#L8-L9

import Mathlib
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsReducedBasisBoundedTypeOfInstance
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_0e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsReducedBasisBoundedTypeOfInstanceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.existsReducedBasisBoundedType_of_instance : ∀ I : AutInst, RedBasis I := by sorry
