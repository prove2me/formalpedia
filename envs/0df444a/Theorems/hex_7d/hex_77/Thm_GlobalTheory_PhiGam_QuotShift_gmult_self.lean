-- Prove2me | Theorems.hex_7d.hex_77.Thm_GlobalTheory_PhiGam_QuotShift_gmult_self
-- name    : GlobalTheory.PhiGam.QuotShift.gmult_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:10:44.506013+00:00
-- url     : https://prove2.me/theorems/7d77428b-bc4a-4728-8ba1-b9b0938adced
-- title:
--   Quot Shift: gmult self
-- statement:
--   The Quot Shift construction uses the gmult self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientMultiplicityShiftLatticeQuotient.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientMultiplicityShiftLatticeQuotient.lean#L99-L102

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChain
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CloseVectorNeZero
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientMultiplicityShiftLatticeQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.QuotShift
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k U : Type} [Field k] [AddCommGroup U] [Module k U]

theorem GlobalTheory.PhiGam.QuotShift.gmult_self (T : Module.End k U) (P : Submodule k U) (x : k) : gmult T P P x = 0 := by sorry
