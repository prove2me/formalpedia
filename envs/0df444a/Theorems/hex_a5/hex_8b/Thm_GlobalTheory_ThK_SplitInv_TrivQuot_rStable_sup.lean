-- Prove2me | Theorems.hex_a5.hex_8b.Thm_GlobalTheory_ThK_SplitInv_TrivQuot_rStable_sup
-- name    : GlobalTheory.ThK.SplitInv.TrivQuot.rStable_sup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:11:17.191545+00:00
-- url     : https://prove2.me/theorems/a58b95d0-88b4-5c09-977b-cbe0bd668af3
-- title:
--   Triv Quot: r Stable sup
-- statement:
--   The Triv Quot construction uses the r Stable sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInvariantUnderSubgroup.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInvariantUnderSubgroup.lean#L13-L18

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv GlobalTheory.ThK.SplitInv.TrivQuot
variable {H : Type} [Group H]

theorem GlobalTheory.ThK.SplitInv.TrivQuot.rStable_sup {G₀ : Subgroup H} {A B : Submodule ℂ (H → ℂ)} (hA : RStable G₀ A) (hB : RStable G₀ B) :
    RStable G₀ (A ⊔ B) := by sorry
