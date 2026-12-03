-- Prove2me | Theorems.hex_c8.hex_55.Thm_P2M_GlobalTheory_MemLoc_ThetaD_isUnit_eval__4a816d5b3062
-- name    : P2M_GlobalTheory_MemLoc_ThetaD_isUnit_eval__4a816d5b3062
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:32:05.122381+00:00
-- url     : https://prove2.me/theorems/c855ab11-dd0e-57e2-a4ff-35e212ea27fa
-- title:
--   P2 M Global Theory Mem Loc Theta D is Unit eval  4a816d5b3062: P2 M Global Theory Mem Loc Theta D is Unit eval  4a816d5b3062
-- statement:
--   The P2 M Global Theory Mem Loc Theta D is Unit eval  4a816d5b3062 construction uses the P2 M Global Theory Mem Loc Theta D is Unit eval  4a816d5b3062 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L22-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L22-L40

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ThetaD
variable {R : Type} [CommRing R] (I : Ideal R)

theorem P2M_GlobalTheory_MemLoc_ThetaD_isUnit_eval__4a816d5b3062 (y : AdicCompletion I R) (hy : IsUnit (AdicCompletion.evalₐ I 1 y)) (n : ℕ) :
    IsUnit (AdicCompletion.evalₐ I n y) := by sorry

alias «GlobalTheory».«MemLoc».«ThetaD».«isUnit_evalₐ» := P2M_GlobalTheory_MemLoc_ThetaD_isUnit_eval__4a816d5b3062
