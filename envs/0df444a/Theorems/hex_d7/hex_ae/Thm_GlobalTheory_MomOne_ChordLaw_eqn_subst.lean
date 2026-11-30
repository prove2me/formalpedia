-- Prove2me | Theorems.hex_d7.hex_ae.Thm_GlobalTheory_MomOne_ChordLaw_eqn_subst
-- name    : GlobalTheory.MomOne.ChordLaw.eqn_subst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:22:17.573824+00:00
-- url     : https://prove2.me/theorems/d7ae9eba-7918-4501-95b3-e98f7bc8bcdd
-- title:
--   Chord Law: eqn subst
-- statement:
--   The Chord Law construction uses the eqn subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L198-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L198-L213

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

theorem GlobalTheory.MomOne.ChordLaw.eqn_subst (W : WeierstrassCurve R) {g : MvPowerSeries σ R} (hg : constantCoeff g = 0)
    (a b : PowerSeries R) :
    PowerSeries.subst g (eqn (W.map PowerSeries.C) a b) =
      eqn (up σ W) (PowerSeries.subst g a) (PowerSeries.subst g b) ∧
    PowerSeries.subst g (fu (W.map PowerSeries.C) a b) =
      fu (up σ W) (PowerSeries.subst g a) (PowerSeries.subst g b) := by sorry
