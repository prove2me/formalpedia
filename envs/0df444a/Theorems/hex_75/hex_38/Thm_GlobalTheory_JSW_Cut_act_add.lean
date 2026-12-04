-- Prove2me | Theorems.hex_75.hex_38.Thm_GlobalTheory_JSW_Cut_act_add
-- name    : GlobalTheory.JSW.Cut.act_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:45:59.223881+00:00
-- url     : https://prove2.me/theorems/75388cb2-11b9-55ad-8d86-9b1647a56f7b
-- title:
--   Cut: act add
-- statement:
--   The Cut construction uses the act add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportComp.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportComp.lean#L25-L26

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

theorem GlobalTheory.JSW.Cut.act_add (T T' : G →₀ ℂ) (f : G → ℂ) (g : G) : act (T + T') f g = act T f g + act T' f g := by sorry
