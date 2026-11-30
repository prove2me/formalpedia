-- Prove2me | Theorems.hex_89.hex_3a.Thm_GlobalTheory_PhiGam_QuotShift_fin_trans
-- name    : GlobalTheory.PhiGam.QuotShift.fin_trans
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:10:52.971907+00:00
-- url     : https://prove2.me/theorems/893ae6ce-c068-43cb-be73-fb4efb65cd87
-- title:
--   Quot Shift: fin trans
-- statement:
--   The Quot Shift construction uses the fin trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientMultiplicityShiftLatticeQuotient.lean#L81-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotientMultiplicityShiftLatticeQuotient.lean#L81-L91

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

theorem GlobalTheory.PhiGam.QuotShift.fin_trans {A B C : Submodule k U} (h : C ≤ B) (h1 : FiniteDimensional k (A.map B.mkQ))
    (h2 : FiniteDimensional k (B.map C.mkQ)) : FiniteDimensional k (A.map C.mkQ) := by sorry
