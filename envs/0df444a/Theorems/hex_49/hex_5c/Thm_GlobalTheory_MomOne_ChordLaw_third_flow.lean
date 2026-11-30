-- Prove2me | Theorems.hex_49.hex_5c.Thm_GlobalTheory_MomOne_ChordLaw_third_flow
-- name    : GlobalTheory.MomOne.ChordLaw.third_flow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:21:41.009691+00:00
-- url     : https://prove2.me/theorems/495caf10-50ea-4cb8-96be-366aa16222fa
-- title:
--   Chord Law: third flow
-- statement:
--   The Chord Law construction uses the third flow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L76-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsFormalGroupAdd.lean#L76-L112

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
variable {A B : Type} [CommRing A] [CommRing B]
variable {R : Type} [CommRing R] [Algebra R A]

theorem GlobalTheory.MomOne.ChordLaw.third_flow [IsDomain A] {D : Derivation R A A} {W : WeierstrassCurve A} (hD : Const D W)
    {u₀ u₁ u₃ l n : A}
    (h₀ : eqn W u₀ (l * u₀ + n) = 0) (h₁ : eqn W u₁ (l * u₁ + n) = 0) (hne : u₀ ≠ u₁)
    (h₃ : k3 W l * u₃ = -(k3 W l * (u₀ + u₁)) - k2 W l n) (hk : k3 W l ≠ 0)
    (j₀ : fu W u₀ (l * u₀ + n) ≠ 0) (j₁ : fu W u₁ (l * u₁ + n) ≠ 0)
    (d₀ : D u₀ = fu W u₀ (l * u₀ + n)) (d₁ : D u₁ = 0) :
    D u₃ = -fu W u₃ (l * u₃ + n) := by sorry
