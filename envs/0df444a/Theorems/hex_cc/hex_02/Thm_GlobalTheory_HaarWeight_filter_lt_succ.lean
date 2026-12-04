-- Prove2me | Theorems.hex_cc.hex_02.Thm_GlobalTheory_HaarWeight_filter_lt_succ
-- name    : GlobalTheory.HaarWeight.filter_lt_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:09:54.387109+00:00
-- url     : https://prove2.me/theorems/cc029b7e-3e0b-52a9-a9c1-2f5fac6981bb
-- title:
--   Haar Weight: filter lt succ
-- statement:
--   The Haar Weight construction uses the filter lt succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramInvariantPowLeHaarWeight.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramInvariantPowLeHaarWeight.lean#L8-L12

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

theorem GlobalTheory.HaarWeight.filter_lt_succ {p n : ℕ} (h : n < p) :
    (univ.filter fun b : Fin p => b.1 < n + 1) = insert ⟨n, h⟩ (univ.filter fun b : Fin p => b.1 < n) := by sorry
