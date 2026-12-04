-- Prove2me | Theorems.hex_9d.hex_22.Thm_GlobalTheory_HoweAdelic_sup_ne_SB_of_howeDuality
-- name    : GlobalTheory.HoweAdelic.sup_ne_SB_of_howeDuality
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:53:54.536618+00:00
-- url     : https://prove2.me/theorems/9d2202c3-7f0c-558b-b115-c89a1c4addfc
-- title:
--   Howe Adelic: sup ne SB of howe Duality
-- statement:
--   The Howe Adelic construction uses the sup ne SB of howe Duality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoatomOfFiniteLength.lean#L42-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoatomOfFiniteLength.lean#L42-L110

import Mathlib
import Definitions.hex_47.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSubSB
import Definitions.hex_37.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoatomOfFiniteLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.HoweAdelic
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweAdelic
open TrivSup

theorem GlobalTheory.HoweAdelic.sup_ne_SB_of_howeDuality : ∀ {Y G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
    (om : G × H →* Module.End ℂ (Y → ℂ)), GlobalTheory.Published.HoweDualityFor om → (∀ x, ∀ φ ∈ SB Y, om x φ ∈ SB Y) →
    ∀ N N', IsLocSub om N → IsLocSub om N' → N ≠ SB Y → N' ≠ SB Y → N ⊔ N' ≠ SB Y := by sorry
