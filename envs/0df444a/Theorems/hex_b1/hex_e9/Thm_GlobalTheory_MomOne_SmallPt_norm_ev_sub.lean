-- Prove2me | Theorems.hex_b1.hex_e9.Thm_GlobalTheory_MomOne_SmallPt_norm_ev_sub
-- name    : GlobalTheory.MomOne.SmallPt.norm_ev_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:55:57.003406+00:00
-- url     : https://prove2.me/theorems/b1e93ba9-7b3c-43db-bd5c-f6721793289c
-- title:
--   Small Pt: norm ev sub
-- statement:
--   The Small Pt construction uses the norm ev sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallPointMultiplicativeCoordinateExistsUnique.lean#L48-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallPointMultiplicativeCoordinateExistsUnique.lean#L48-L74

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

theorem GlobalTheory.MomOne.SmallPt.norm_ev_sub {f : ℂ_[q]⟦X⟧} (hf : Bd 1 f) {a b : ℂ_[q]} {r : ℝ} (hr : r < 1) (ha : ‖a‖ ≤ r)
    (hb : ‖b‖ ≤ r) : ‖ev f a - ev f b - coeff 1 f * (a - b)‖ ≤ r * ‖a - b‖ := by sorry
