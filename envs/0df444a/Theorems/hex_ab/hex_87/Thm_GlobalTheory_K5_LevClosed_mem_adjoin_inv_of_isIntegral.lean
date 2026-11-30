-- Prove2me | Theorems.hex_ab.hex_87.Thm_GlobalTheory_K5_LevClosed_mem_adjoin_inv_of_isIntegral
-- name    : GlobalTheory.K5.LevClosed.mem_adjoin_inv_of_isIntegral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:13:16.626082+00:00
-- url     : https://prove2.me/theorems/ab87eec4-b315-4352-a76f-e05857f2dca4
-- title:
--   Lev Closed: mem adjoin inv of is Integral
-- statement:
--   The Lev Closed construction uses the mem adjoin inv of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerLevelAdjoinRootsIntegrallyClosedQuotient.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerLevelAdjoinRootsIntegrallyClosedQuotient.lean#L14-L34

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelAdjoinRootsIntegrallyClosedQuotient
import Theorems.hex_ce.hex_8d.Thm_GlobalTheory_KumDlog_IsDer_adjoin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.LevClosed
open Polynomial

theorem GlobalTheory.K5.LevClosed.mem_adjoin_inv_of_isIntegral {R K : Type*} [CommRing R] [Field K] [Algebra R K] {z : K}
    (hz : z ≠ 0) (hi : IsIntegral R z) : z ∈ Algebra.adjoin R {z⁻¹} := by sorry
