-- Prove2me | Theorems.hex_99.hex_0f.Thm_GlobalTheory_QLogStep_constantCoeff_up_eq_zero
-- name    : GlobalTheory.QLogStep.constantCoeff_up_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T03:54:09.053782+00:00
-- url     : https://prove2.me/theorems/990f63e3-8b79-5d2b-a0d5-6f1440a73e12
-- title:
--   QLog Step: constant Coeff up eq zero
-- statement:
--   The QLog Step construction uses the constant Coeff up eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmDivisionStepDecomposition.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmDivisionStepDecomposition.lean#L18-L21

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentOfQuasiLogarithmStatement
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegralStatement
import Definitions.hex_3d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDecompositionOfTangentDivisibleByPStatement
import Definitions.hex_c5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfLinearZeroCoboundaryZeroFractionsStatement
import Definitions.hex_87.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDivisionStepDecomposition
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_CommonField_HomOf_up
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.QLogStep
variable {O E : Type} [CommRing O] [CommRing E] [Algebra O E] {d : ℕ}

theorem GlobalTheory.QLogStep.constantCoeff_up_eq_zero {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O}
    (hμ : ∀ i, constantCoeff (μ i) = 0) (i : Fin d) : constantCoeff (up E μ i) = 0 := by sorry
