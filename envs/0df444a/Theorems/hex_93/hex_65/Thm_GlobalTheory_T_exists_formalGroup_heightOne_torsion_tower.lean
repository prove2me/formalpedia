-- Prove2me | Theorems.hex_93.hex_65.Thm_GlobalTheory_T_exists_formalGroup_heightOne_torsion_tower
-- name    : GlobalTheory.T.exists_formalGroup_heightOne_torsion_tower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:21:29.555053+00:00
-- url     : https://prove2.me/theorems/93652d78-ec4a-4f0c-83e3-b8e0280be775
-- title:
--   T: exists formal Group height One torsion tower
-- statement:
--   The T construction uses the exists formal Group height One torsion tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupHeightOneTorsionTowerStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupHeightOneTorsionTowerStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupHeightOneTorsionTower
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_b0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupHeightOneTorsionTowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_formalGroup_heightOne_torsion_tower : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K] (p : ℕ) [Fact p.Prime] (F : FormalGroup K), Intg F.toPowerSeries → ‖PowerSeries.coeff p (nMul F p)‖ = 1 → (∀ k < p, ‖PowerSeries.coeff k (nMul F p)‖ < 1) → ∃ t : ℕ → K, (∀ n, ‖t n‖ < 1) ∧ t 0 = 0 ∧ t 1 ≠ 0 ∧ ∀ n, ev1 (nMul F p) (t (n + 1)) = t n := by sorry
