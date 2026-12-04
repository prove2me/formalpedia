-- Prove2me | Theorems.hex_a7.hex_71.Thm_GlobalTheory_RowVand_one_le_prod_of_le
-- name    : GlobalTheory.RowVand.one_le_prod_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:22:57.209622+00:00
-- url     : https://prove2.me/theorems/a771f18b-470c-5aae-a563-8bfbf5d3bd9f
-- title:
--   Row Vand: one le prod of le
-- statement:
--   The Row Vand construction uses the one le prod of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FirstVandermondeNodeLargeOfSmallThreshold.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FirstVandermondeNodeLargeOfSmallThreshold.lean#L15-L17

import Mathlib
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstVandermondeNodeLargeOfSmallThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.RowVand
open Formalism.FourierDecayAlt Finset

theorem GlobalTheory.RowVand.one_le_prod_of_le {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by sorry
