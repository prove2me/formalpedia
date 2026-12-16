-- Prove2me | Theorems.hex_86.hex_a1.Thm_GlobalTheory_T_mvPowerSeries_isAdicComplete_map_C_of_noetherian
-- name    : GlobalTheory.T.mvPowerSeries_isAdicComplete_map_C_of_noetherian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:57:30.252014+00:00
-- url     : https://prove2.me/theorems/86a1c024-55d1-5524-993e-e40ace451a90
-- title:
--   T: mv Power Series is Adic Complete map C of noetherian
-- statement:
--   The T construction uses the mv Power Series is Adic Complete map C of noetherian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesIsAdicCompleteMapCOfNoetherianStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesIsAdicCompleteMapCOfNoetherianStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesIsAdicCompleteMapCOfNoetherian
import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesIsAdicCompleteMapCOfNoetherianStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mvPowerSeries_isAdicComplete_map_C_of_noetherian : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R), IsAdicComplete I R → ∀ n : ℕ, IsAdicComplete (I.map (MvPowerSeries.C : R →+* MvPowerSeries (Fin n) R)) (MvPowerSeries (Fin n) R) := by sorry
