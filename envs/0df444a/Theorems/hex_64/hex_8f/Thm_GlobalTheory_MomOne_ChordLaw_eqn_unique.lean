-- Prove2me | Theorems.hex_64.hex_8f.Thm_GlobalTheory_MomOne_ChordLaw_eqn_unique
-- name    : GlobalTheory.MomOne.ChordLaw.eqn_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:22:17.099064+00:00
-- url     : https://prove2.me/theorems/648f4020-8046-4c5d-a2dd-02d8436c18cb
-- title:
--   Chord Law: eqn unique
-- statement:
--   The Chord Law construction uses the eqn unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L166-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L166-L173

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChordLaw
open MvPowerSeries
variable {R : Type} [CommRing R] {σ : Type}

theorem GlobalTheory.MomOne.ChordLaw.eqn_unique {W : WeierstrassCurve (MvPowerSeries σ R)} {u w w' : MvPowerSeries σ R}
    (hu : constantCoeff u = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (h : eqn W u w = 0) (h' : eqn W u w' = 0) : w = w' := by sorry
