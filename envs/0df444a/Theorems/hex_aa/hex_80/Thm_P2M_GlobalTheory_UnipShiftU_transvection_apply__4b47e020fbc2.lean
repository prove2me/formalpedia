-- Prove2me | Theorems.hex_aa.hex_80.Thm_P2M_GlobalTheory_UnipShiftU_transvection_apply__4b47e020fbc2
-- name    : P2M_GlobalTheory_UnipShiftU_transvection_apply__4b47e020fbc2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:50:53.678899+00:00
-- url     : https://prove2.me/theorems/aa801ab4-5d12-55ab-9f86-75f098032710
-- title:
--   P2 M Global Theory Unip Shift U transvection apply  4b47e020fbc2: P2 M Global Theory Unip Shift U transvection apply  4b47e020fbc2
-- statement:
--   The P2 M Global Theory Unip Shift U transvection apply  4b47e020fbc2 construction uses the P2 M Global Theory Unip Shift U transvection apply  4b47e020fbc2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalWeylCellTranslate.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalWeylCellTranslate.lean#L66-L70

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWeylCellTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.UnipShiftU
variable {L : Type} [Field L]

theorem P2M_GlobalTheory_UnipShiftU_transvection_apply__4b47e020fbc2 {n : ℕ} (a a' : Fin n) (d : L) (i j : Fin n) :
    Matrix.transvection a a' d i j = (if i = j then 1 else 0) + (if i = a ∧ j = a' then d else 0) := by sorry

alias «GlobalTheory».«UnipShiftU».«transvection_apply'» := P2M_GlobalTheory_UnipShiftU_transvection_apply__4b47e020fbc2
