-- Prove2me | Theorems.hex_92.hex_9b.Thm_GlobalTheory_LocRankBig_totallyDisconnected
-- name    : GlobalTheory.LocRankBig.totallyDisconnected
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:39:41.173264+00:00
-- url     : https://prove2.me/theorems/929b52d0-1483-59cd-98d6-178559610ac6
-- title:
--   Loc Rank Big: totally Disconnected
-- statement:
--   The Loc Rank Big construction uses the totally Disconnected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLeviProjTwo.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousLeviProjTwo.lean#L20-L26

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatDistributionEqZeroBaire
import Definitions.hex_2c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlParabolicOrbitRepresentatives
import Definitions.hex_68.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitStabilizerDeterminantCharacter
import Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
import Definitions.hex_34.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviProjTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocRankBig
open GlobalTheory.SmGL GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocRankBig.totallyDisconnected : TotallyDisconnectedSpace k := by sorry
