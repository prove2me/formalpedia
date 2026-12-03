-- Prove2me | Theorems.hex_c3.hex_1d.Thm_P2M_GlobalTheory_MemLoc_TateTwist__C_algebraMap_2466d7673880
-- name    : P2M_GlobalTheory_MemLoc_TateTwist__C_algebraMap_2466d7673880
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T07:41:09.390138+00:00
-- url     : https://prove2.me/theorems/c31d3c3b-e5da-595a-aca1-2f93e956891d
-- title:
--   P2 M Global Theory Mem Loc Tate Twist  C algebra Map 2466d7673880: P2 M Global Theory Mem Loc Tate Twist  C algebra Map 2466d7673880
-- statement:
--   The P2 M Global Theory Mem Loc Tate Twist  C algebra Map 2466d7673880 construction uses the P2 M Global Theory Mem Loc Tate Twist  C algebra Map 2466d7673880 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfTateTwistInvariantFiniteExtension.lean#L292-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfTateTwistInvariantFiniteExtension.lean#L292-L295

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AxSenTateComplexPadicFixedClosure
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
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
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.TateTwist
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc_TateTwist__C_algebraMap_2466d7673880 (g : GQ l) (c : ℚ_[l]) :
    Per.σC g (algebraMap ℚ_[l] ℂ_[l] c) = algebraMap ℚ_[l] ℂ_[l] c := by sorry

alias «GlobalTheory».«MemLoc».«TateTwist».«σC_algebraMap» := P2M_GlobalTheory_MemLoc_TateTwist__C_algebraMap_2466d7673880
