-- Prove2me | Theorems.hex_b4.hex_67.Thm_GlobalTheory_HaarWeight_one_le_partial
-- name    : GlobalTheory.HaarWeight.one_le_partial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:09:54.838867+00:00
-- url     : https://prove2.me/theorems/b467648b-dfe2-5d5f-b019-22465c161323
-- title:
--   Haar Weight: one le partial
-- statement:
--   The Haar Weight construction uses the one le partial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramInvariantPowLeHaarWeight.lean#L44-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramInvariantPowLeHaarWeight.lean#L44-L87

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_41.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramInvariantPowLeHaarWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Finset
open GlobalTheory GlobalTheory.HaarWeight

theorem GlobalTheory.HaarWeight.one_le_partial {p : ℕ} (T : Fin p → ℝ) (m : Fin p → ℕ) (M : ℕ)
    (hN : ∀ a : Fin p, 1 ≤ ∏ b ∈ univ.filter (fun b : Fin p => b ≤ a), T b) (hT : ∀ a, 0 ≤ T a)
    (hm : ∀ a, m a ≤ M) :
    1 ≤ (∏ a : Fin p, ∏ b ∈ univ.filter (fun b : Fin p => b ≤ a), T b) ^ M * ∏ a, T a ^ m a := by sorry
