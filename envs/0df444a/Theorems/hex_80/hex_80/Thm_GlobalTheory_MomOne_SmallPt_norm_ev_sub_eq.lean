-- Prove2me | Theorems.hex_80.hex_80.Thm_GlobalTheory_MomOne_SmallPt_norm_ev_sub_eq
-- name    : GlobalTheory.MomOne.SmallPt.norm_ev_sub_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:55:00.963094+00:00
-- url     : https://prove2.me/theorems/8080a369-7b67-40d1-a712-1a755689b921
-- title:
--   Small Pt: norm ev sub eq
-- statement:
--   The Small Pt construction uses the norm ev sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallPointMultiplicativeCoordinateExistsUnique.lean#L76-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallPointMultiplicativeCoordinateExistsUnique.lean#L76-L91

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_17.hex_82.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUnique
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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallPt
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.SmallPt.norm_ev_sub_eq {f : ℂ_[q]⟦X⟧} (hf : Bd 1 f) (h1 : ‖coeff 1 f‖ = 1) {a b : ℂ_[q]} (ha : ‖a‖ < 1)
    (hb : ‖b‖ < 1) : ‖ev f a - ev f b‖ = ‖a - b‖ := by sorry
