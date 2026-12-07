-- Prove2me | Theorems.hex_8c.hex_4d.Thm_GlobalTheory_ThK_SplitInv_TrivQuot_invariant_of_compRed_quotTriv
-- name    : GlobalTheory.ThK.SplitInv.TrivQuot.invariant_of_compRed_quotTriv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:43.471844+00:00
-- url     : https://prove2.me/theorems/8c4d5ff3-eebd-5c61-851d-6a0a098f1e35
-- title:
--   Triv Quot: invariant of comp Red quot Triv
-- statement:
--   The Triv Quot construction uses the invariant of comp Red quot Triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInvariantUnderSubgroup.lean#L31-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RightInvariantUnderSubgroup.lean#L31-L90

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightInvariantUnderSubgroup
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

theorem GlobalTheory.ThK.SplitInv.TrivQuot.invariant_of_compRed_quotTriv :
    ∀ (H : Type) [Group H] (G₀ : Subgroup H) (S : Submodule ℂ (H → ℂ)), RStable G₀ S → CompRed G₀ S → QuotTriv G₀ S →
      ∀ φ ∈ S, ∀ k ∈ G₀, ∀ g, φ (g * k) = φ g := by sorry
