-- Prove2me | Theorems.hex_a6.hex_65.Thm_P2M_GlobalTheory_MemLoc_ThetaD_factorPow_eval__6c811ba34f0b
-- name    : P2M_GlobalTheory_MemLoc_ThetaD_factorPow_eval__6c811ba34f0b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T06:32:19.867819+00:00
-- url     : https://prove2.me/theorems/a665cfea-ee72-5825-bf08-23bc8347be2c
-- title:
--   P2 M Global Theory Mem Loc Theta D factor Pow eval  6c811ba34f0b: P2 M Global Theory Mem Loc Theta D factor Pow eval  6c811ba34f0b
-- statement:
--   The P2 M Global Theory Mem Loc Theta D factor Pow eval  6c811ba34f0b construction uses the P2 M Global Theory Mem Loc Theta D factor Pow eval  6c811ba34f0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaBdRPlusSurjectiveKerUnitsEquivariant.lean#L14-L20

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Theorems.hex_8e.hex_63.Thm_P2M_FactorPowerEval_Bridge_AdicMaps_factorPow_eval__22c7b3fad59c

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

theorem P2M_GlobalTheory_MemLoc_ThetaD_factorPow_eval__6c811ba34f0b {m n : ℕ} (h : m ≤ n) (y : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n y) = AdicCompletion.evalₐ I m y := by sorry

alias «GlobalTheory».«MemLoc».«ThetaD».«factorPow_evalₐ» := P2M_GlobalTheory_MemLoc_ThetaD_factorPow_eval__6c811ba34f0b
