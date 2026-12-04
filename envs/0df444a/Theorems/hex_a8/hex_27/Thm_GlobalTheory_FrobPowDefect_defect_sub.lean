-- Prove2me | Theorems.hex_a8.hex_27.Thm_GlobalTheory_FrobPowDefect_defect_sub
-- name    : GlobalTheory.FrobPowDefect.defect_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:53:57.614563+00:00
-- url     : https://prove2.me/theorems/a82752c6-4af7-5a80-a7c7-822573874a56
-- title:
--   Frob Pow Defect: defect sub
-- statement:
--   The Frob Pow Defect construction uses the defect sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmLevelOneDefectFrobeniusPow.lean#L154-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmLevelOneDefectFrobeniusPow.lean#L154-L161

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_bb.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubIn
import Definitions.hex_cc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmulSucc
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupFormalChartEvNatMultipleEqConvPowerStatement
import Definitions.hex_db.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmLevelOneDefectFrobeniusPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobPowDefect
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]

theorem GlobalTheory.FrobPowDefect.defect_sub {d : ℕ} (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B) (n : ℕ)
    (h0 : ∀ i, constantCoeff (nmul μ n i) = 0) (f g : MvPowerSeries (Fin d) Q) :
    defect μ n (f - g) = defect μ n f - defect μ n g := by sorry
