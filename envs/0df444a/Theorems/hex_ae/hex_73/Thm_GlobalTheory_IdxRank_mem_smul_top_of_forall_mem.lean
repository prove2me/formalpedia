-- Prove2me | Theorems.hex_ae.hex_73.Thm_GlobalTheory_IdxRank_mem_smul_top_of_forall_mem
-- name    : GlobalTheory.IdxRank.mem_smul_top_of_forall_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:08:02.59932+00:00
-- url     : https://prove2.me/theorems/ae73e46e-df4a-5e4a-8506-2a6f9eee81fa
-- title:
--   Idx Rank: mem smul top of forall mem
-- statement:
--   The Idx Rank construction uses the mem smul top of forall mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardQuotMatrixRangeDvrEqResiduePowCorank.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardQuotMatrixRangeDvrEqResiduePowCorank.lean#L8-L14

import Mathlib
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_53.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatHecke GlobalTheory.SatakeInv
open GlobalTheory GlobalTheory.IdxRank

theorem GlobalTheory.IdxRank.mem_smul_top_of_forall_mem {O : Type} [CommRing O] (I : Ideal O) {r : ℕ}
    (z : Fin r → O) (hz : ∀ i, z i ∈ I) : z ∈ I • (⊤ : Submodule O (Fin r → O)) := by sorry
