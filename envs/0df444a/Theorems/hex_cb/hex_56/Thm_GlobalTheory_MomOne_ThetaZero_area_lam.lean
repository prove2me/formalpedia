-- Prove2me | Theorems.hex_cb.hex_56.Thm_GlobalTheory_MomOne_ThetaZero_area_lam
-- name    : GlobalTheory.MomOne.ThetaZero.area_lam
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:55:30.212799+00:00
-- url     : https://prove2.me/theorems/cb56b474-047a-5068-9041-8552e51fa55f
-- title:
--   Theta Zero: area lam
-- statement:
--   The Theta Zero construction uses the area lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsImagQuadOrderPairAndEvenTheta.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsImagQuadOrderPairAndEvenTheta.lean#L58-L60

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_19.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTwoTorsionBasicProperties
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImConjMulEqIntMulArea
import Definitions.hex_af.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsImagQuadOrderPairAndEvenTheta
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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ThetaZero

theorem GlobalTheory.MomOne.ThetaZero.area_lam {d : ℕ} (hd : 0 < d) : Formalism.MainNotions.TaylorLogMetric.area (lam d) = Real.sqrt d / 2 := by sorry
