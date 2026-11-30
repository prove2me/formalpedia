-- Prove2me | Theorems.hex_cc.hex_05.Thm_GlobalTheory_LvT_natAbs_lamT_le_Wt
-- name    : GlobalTheory.LvT.natAbs_lamT_le_Wt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:41:19.837332+00:00
-- url     : https://prove2.me/theorems/cc053cf2-cde2-520d-862a-d536ec18dd62
-- title:
--   Lv T: nat Abs lam T le Wt
-- statement:
--   The Lv T construction uses the nat Abs lam T le Wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WtBoundsOfNonneg.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WtBoundsOfNonneg.lean#L11-L22

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_12.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WtBoundsOfNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
open GlobalTheory GlobalTheory.LvT
variable {D : D7} {u : D.what₂.Word}

theorem GlobalTheory.LvT.natAbs_lamT_le_Wt (X : Ch D u) (j : ℕ) (hj : j ≤ D.R.m) (τ : D.what₂.Tau) (a : Fin (D.R.N j))
    (ha : ¬ (a.1 = 0 ∧ τ ∈ tops D)) : ((PtModel.lamT X j τ).w a).natAbs ≤ Wt X τ := by sorry
