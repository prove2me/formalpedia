-- Prove2me | Theorems.hex_d0.hex_cf.Thm_GlobalTheory_JSW_Cut_act_congr
-- name    : GlobalTheory.JSW.Cut.act_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:06.448644+00:00
-- url     : https://prove2.me/theorems/d0cf3c5a-42c5-5ab5-86e8-c98644f6df2f
-- title:
--   Cut: act congr
-- statement:
--   The Cut construction uses the act congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportComp.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportComp.lean#L55-L57

import Mathlib
import Definitions.hex_49.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicFin
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut
open GlobalTheory.JSW.KirFin
variable {G : Type} [Monoid G]

theorem GlobalTheory.JSW.Cut.act_congr (T : G →₀ ℂ) {f f' : G → ℂ} {g : G} (h : ∀ k ∈ T.support, f (g * k) = f' (g * k)) :
    act T f g = act T f' g := by sorry
