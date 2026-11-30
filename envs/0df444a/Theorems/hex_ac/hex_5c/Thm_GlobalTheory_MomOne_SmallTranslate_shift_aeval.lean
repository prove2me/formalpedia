-- Prove2me | Theorems.hex_ac.hex_5c.Thm_GlobalTheory_MomOne_SmallTranslate_shift_aeval
-- name    : GlobalTheory.MomOne.SmallTranslate.shift_aeval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:00:40.047978+00:00
-- url     : https://prove2.me/theorems/ac5c242b-26e6-54db-9e5c-88dc2fd9c861
-- title:
--   Small Translate: shift aeval
-- statement:
--   The Small Translate construction uses the shift aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MultiplicativeShiftEqTranslateBySmallPoint.lean#L41-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MultiplicativeShiftEqTranslateBySmallPoint.lean#L41-L60

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DvdAevalSubAevalTwo
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_1e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTranslate
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.SmallTranslate.shift_aeval {ζ : ℂ_[q]} (h : ‖ζ - 1‖ < 1) {u w : ℂ_[q]⟦X⟧} (hu : Bdd u) (hw : Bdd w)
    (P : MvPolynomial (Fin 2) ℂ_[q]) :
    Bdd (MvPolynomial.aeval ![u, w] P) ∧
      shiftS ζ (MvPolynomial.aeval ![u, w] P) = MvPolynomial.aeval ![shiftS ζ u, shiftS ζ w] P := by sorry
