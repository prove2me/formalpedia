-- Prove2me | Theorems.hex_bd.hex_9f.Thm_GlobalTheory_PhiGam_Window_vv_coe
-- name    : GlobalTheory.PhiGam.Window.vv_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:57:06.391747+00:00
-- url     : https://prove2.me/theorems/bd9f2934-bb7e-408c-8dec-7b4cc32ea0b8
-- title:
--   Window: vv coe
-- statement:
--   The Window construction uses the vv coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NabBijectiveWindow.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NabBijectiveWindow.lean#L57-L58

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Window
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]

theorem GlobalTheory.PhiGam.Window.vv_coe : vv k = ((PowerSeries.X : k⟦X⟧) : k⸨X⸩) := by sorry
