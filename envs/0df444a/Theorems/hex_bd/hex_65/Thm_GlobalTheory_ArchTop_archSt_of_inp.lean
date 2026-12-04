-- Prove2me | Theorems.hex_bd.hex_65.Thm_GlobalTheory_ArchTop_archSt_of_inp
-- name    : GlobalTheory.ArchTop.archSt_of_inp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:38:26.583118+00:00
-- url     : https://prove2.me/theorems/bd65a7cc-9c10-5c39-90dd-7e42e9adefce
-- title:
--   Arch Top: arch St of inp
-- statement:
--   The Arch Top construction uses the arch St of inp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaJetClassSumArchimedeanBoundOfCmTheta.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaJetClassSumArchimedeanBoundOfCmTheta.lean#L12-L18

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_b2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeUnitNormSqNonneg
import Definitions.hex_23.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaJetClassSumArchimedeanBoundOfCmTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ArchTop

theorem GlobalTheory.ArchTop.archSt_of_inp : (∀ D, Inp D) → ArchSt := by sorry
