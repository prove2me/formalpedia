-- Prove2me | Theorems.hex_7d.hex_86.Thm_GlobalTheory_LvT_ColSharp_Uprod_mem
-- name    : GlobalTheory.LvT.ColSharp.Uprod_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:49:28.270137+00:00
-- url     : https://prove2.me/theorems/7d861ffc-0c26-40e8-a3d3-9ec32d7c5f87
-- title:
--   Col Sharp: Uprod mem
-- statement:
--   The Col Sharp construction uses the Uprod mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelChainSharpColumnValuationOfStability.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelChainSharpColumnValuationOfStability.lean#L42-L43

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_fb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfStability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
open GlobalTheory.LvT.ColSharp
variable {D : D7} {u : D.what₂.Word} (X : Ch D u)
variable {X}

theorem GlobalTheory.LvT.ColSharp.Uprod_mem (hF : FormsStable X) {i : ℕ} (hi : i ≤ D.R.m) (w : D.what₂.places.Pl) {φ : Fn X i}
    (hφ : φ ∈ X.fm.Fi i) : Uprod X i w φ ∈ X.fm.Fi i := by sorry
