-- Prove2me | Theorems.hex_54.hex_24.Thm_GlobalTheory_JSW_Cut_act_finsupp_sum
-- name    : GlobalTheory.JSW.Cut.act_finsupp_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:53:48.392457+00:00
-- url     : https://prove2.me/theorems/542433a2-48d6-532b-8caf-437f98e9c333
-- title:
--   Cut: act finsupp sum
-- statement:
--   The Cut construction uses the act finsupp sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportComp.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportComp.lean#L39-L41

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

theorem GlobalTheory.JSW.Cut.act_finsupp_sum {α : Type} (T : α →₀ ℂ) (t : α → ℂ → G →₀ ℂ) (f : G → ℂ) (g : G) :
    act (T.sum t) f g = T.sum fun a c => act (t a c) f g := by sorry
