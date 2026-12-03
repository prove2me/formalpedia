-- Prove2me | Theorems.hex_9d.hex_08.Thm_GlobalTheory_Per_Val_le_vf_iff
-- name    : GlobalTheory.Per.Val.le_vf_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:33:35.606368+00:00
-- url     : https://prove2.me/theorems/9d08b10f-f1ab-5625-92b5-253974e5ce21
-- title:
--   Val: le vf iff
-- statement:
--   The Val construction uses the le vf iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAddValuationFinExt.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAddValuationFinExt.lean#L102-L110

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.Val
variable {l : ℕ} [Fact l.Prime]
open Polynomial
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Per.Val.le_vf_iff (x : _root_.Formalism.BasicNotions.Loc.Om l) (q : ℚ) :
    (q : WithTop ℚ) ≤ _root_.GlobalTheory.Per.Val.vf x ↔ ‖x‖ ≤ (l : ℝ) ^ (-(q : ℝ)) := by sorry
