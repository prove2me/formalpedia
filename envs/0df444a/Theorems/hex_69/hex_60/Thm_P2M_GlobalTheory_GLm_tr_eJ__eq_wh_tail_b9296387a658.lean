-- Prove2me | Theorems.hex_69.hex_60.Thm_P2M_GlobalTheory_GLm_tr_eJ__eq_wh_tail_b9296387a658
-- name    : P2M_GlobalTheory_GLm_tr_eJ__eq_wh_tail_b9296387a658
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:46:52.728051+00:00
-- url     : https://prove2.me/theorems/6960f283-da54-4ab3-adb1-3ad9a7cc8e5e
-- title:
--   P2 M Global Theory GLm tr e J  eq wh tail b9296387a658: P2 M Global Theory GLm tr e J  eq wh tail b9296387a658
-- statement:
--   The P2 M Global Theory GLm tr e J  eq wh tail b9296387a658 construction uses the P2 M Global Theory GLm tr e J  eq wh tail b9296387a658 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L225-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L225-L276

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfIsUniUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm GlobalTheory.GLm.TraceTail
open scoped Classical

theorem P2M_GlobalTheory_GLm_tr_eJ__eq_wh_tail_b9296387a658 (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ) (N k : ℕ) (χ : Gn g N → ℂ)
    (hk : k < N) :
    tr (eJ' g N k ψ) χ = wh ψ (fun h : Gn g k => tail ψ (k + 1) χ (diag1 h (k + 1))) := by sorry

alias «GlobalTheory».«GLm».«tr_eJ'_eq_wh_tail» := P2M_GlobalTheory_GLm_tr_eJ__eq_wh_tail_b9296387a658
