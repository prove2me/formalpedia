-- Prove2me | Theorems.hex_a9.hex_74.Thm_GlobalTheory_QLog_OpLin_coeff_inr
-- name    : GlobalTheory.QLog.OpLin.coeff_inr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:04:37.940479+00:00
-- url     : https://prove2.me/theorems/a974d277-5554-5476-afde-780e4556bd02
-- title:
--   Op Lin: coeff inr
-- statement:
--   The Op Lin construction uses the coeff inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFormalGroupLawEvalPointsOfDegreeLeOne.lean#L91-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFormalGroupLawEvalPointsOfDegreeLeOne.lean#L91-L99

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_3c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFormalGroupLawEvalPointsOfDegreeLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.OpLin
variable {B O : Type} [CommRing B] [CommRing O] {d : ℕ}

theorem GlobalTheory.QLog.OpLin.coeff_inr {θ : B →+* O} {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B} (hμ : IsLift θ μ)
    (i j : Fin d) : coeff (Finsupp.single (Sum.inr j) 1) (μ i) = if j = i then 1 else 0 := by sorry
