-- Prove2me | Theorems.hex_60.hex_fb.Thm_GlobalTheory_HaarWeight_sum_exponent
-- name    : GlobalTheory.HaarWeight.sum_exponent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:09:34.2633+00:00
-- url     : https://prove2.me/theorems/60fbc2dd-bf39-508f-8ef1-1c95cd1d801e
-- title:
--   Haar Weight: sum exponent
-- statement:
--   The Haar Weight construction uses the sum exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramInvariantPowLeHaarWeight.lean#L89-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramInvariantPowLeHaarWeight.lean#L89-L110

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

theorem GlobalTheory.HaarWeight.sum_exponent {r : ℕ} (c : Composition (r + 1)) : ∀ n, n ≤ c.length →
    ∑ b ∈ univ.filter (fun b : Fin c.length => b.1 < n),
      (2 * r + 1 + c.blocksFun b - 2 * c.sizeUpTo (b.1 + 1)) * c.blocksFun b =
      c.sizeUpTo n * (2 * r + 1 - c.sizeUpTo n) := by sorry
