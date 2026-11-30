-- Prove2me | Theorems.hex_cb.hex_fb.Thm_GlobalTheory_T_card_quot_matrix_range_dvr_eq_residue_pow_corank
-- name    : GlobalTheory.T.card_quot_matrix_range_dvr_eq_residue_pow_corank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:18:36.411452+00:00
-- url     : https://prove2.me/theorems/cbfbb85f-cf36-519d-9eb6-10b1dc8ef4d3
-- title:
--   T: card quot matrix range dvr eq residue pow corank
-- statement:
--   The T construction uses the card quot matrix range dvr eq residue pow corank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardQuotMatrixRangeDvrEqResiduePowCorankStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardQuotMatrixRangeDvrEqResiduePowCorankStatement.lean#L7-L8

import Mathlib
import Definitions.hex_53.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorank
import Mathlib
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardQuotMatrixRangeDvrEqResiduePowCorankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatHecke GlobalTheory.SatakeInv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_quot_matrix_range_dvr_eq_residue_pow_corank : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] (r : ℕ) (A : Matrix (Fin r) (Fin r) O), IsLocalRing.maximalIdeal O • (⊤ : Submodule O (Fin r → O)) ≤ LinearMap.range A.mulVecLin → Nat.card ((Fin r → O) ⧸ LinearMap.range A.mulVecLin) = qRes O ^ (r - (A.map (IsLocalRing.residue O)).rank) := by sorry
