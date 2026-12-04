-- Prove2me | Theorems.hex_6d.hex_97.Thm_GlobalTheory_JSW_Cut_act_finset_sum
-- name    : GlobalTheory.JSW.Cut.act_finset_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:33:29.286073+00:00
-- url     : https://prove2.me/theorems/6d978202-ea5e-52c1-a289-f36b5a893931
-- title:
--   Cut: act finset sum
-- statement:
--   The Cut construction uses the act finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportComp.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportComp.lean#L32-L37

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

theorem GlobalTheory.JSW.Cut.act_finset_sum {ι : Type} (s : Finset ι) (T : ι → G →₀ ℂ) (f : G → ℂ) (g : G) :
    act (∑ i ∈ s, T i) f g = ∑ i ∈ s, act (T i) f g := by sorry
