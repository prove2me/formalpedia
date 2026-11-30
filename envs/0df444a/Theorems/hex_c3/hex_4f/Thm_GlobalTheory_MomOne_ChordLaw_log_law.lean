-- Prove2me | Theorems.hex_c3.hex_4f.Thm_GlobalTheory_MomOne_ChordLaw_log_law
-- name    : GlobalTheory.MomOne.ChordLaw.log_law
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:21:53.88184+00:00
-- url     : https://prove2.me/theorems/c34fbef4-80d7-41ec-bca8-dd0a7f0a774d
-- title:
--   Chord Law: log law
-- statement:
--   The Chord Law construction uses the log law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L378-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L378-L411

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
variable {k : Type} [CommRing k] {σ τ : Type}

theorem GlobalTheory.MomOne.ChordLaw.log_law [IsAddTorsionFree k] {W : WeierstrassCurve k} {U V ℓ : PowerSeries k} {c : k}
    (hV : PowerSeries.constantCoeff V = 0)
    (hℓ : PowerSeries.constantCoeff ℓ = 0)
    (hUℓ : PowerSeries.subst ℓ U = PowerSeries.X (R := k))
    (he : eqn (W.map PowerSeries.C) U V = 0)
    (hd : PowerSeries.derivative k U = PowerSeries.C c * fu (W.map PowerSeries.C) U V)
    {F G : MvPowerSeries (Fin 2) k} {w : Fin 2 → MvPowerSeries (Fin 2) k}
    (hF : constantCoeff F = 0) (hG : constantCoeff G = 0) (hFG : eqn (up _ W) F G = 0)
    (hw : ∀ i, constantCoeff (w i) = 0 ∧ eqn (up _ W) (X i) (w i) = 0 ∧
        fu (up _ W) (X i) (w i) * pderiv k i F = fu (up _ W) F G) :
    PowerSeries.subst F ℓ = PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) k) ℓ +
      PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) k) ℓ := by sorry
