-- Prove2me | Theorems.hex_c2.hex_6b.Thm_GlobalTheory_SobAtOne_ofReal_list_sum
-- name    : GlobalTheory.SobAtOne.ofReal_list_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:58:45.016558+00:00
-- url     : https://prove2.me/theorems/c26b58b7-b00e-50d5-99d2-d28d705f1c87
-- title:
--   Sob At One: of Real list sum
-- statement:
--   The Sob At One construction uses the of Real list sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SobolevInequalityAtIdentityBesselModelUnitaryGro.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SobolevInequalityAtIdentityBesselModelUnitaryGro.lean#L17-L24

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_af.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompact
import Definitions.hex_50.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpen
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightDerivativeSmoothOnIndefiniteUnitaryGroupStatement
import Definitions.hex_cf.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnitaryHaarTransportDiagonalStatement
import Definitions.hex_de.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevValueAtOneFixedCompactDiagSignUnitaryStatement
import Definitions.hex_fe.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevInequalityAtIdentityBesselModelUnitaryGro
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ContDiff ENNReal
open GlobalTheory GlobalTheory.SobAtOne

theorem GlobalTheory.SobAtOne.ofReal_list_sum {α : Type*} (S : List α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    ENNReal.ofReal (S.map g).sum = (S.map fun a => ENNReal.ofReal (g a)).sum := by sorry
