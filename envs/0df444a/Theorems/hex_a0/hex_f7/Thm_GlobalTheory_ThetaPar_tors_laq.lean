-- Prove2me | Theorems.hex_a0.hex_f7.Thm_GlobalTheory_ThetaPar_tors_laq
-- name    : GlobalTheory.ThetaPar.tors_laq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:21:03.783887+00:00
-- url     : https://prove2.me/theorems/a0f73e23-3902-5d24-8ad2-b51ccb298659
-- title:
--   Theta Par: tors laq
-- statement:
--   The Theta Par construction uses the tors laq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslateLogNormParallelogramLaw.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslateLogNormParallelogramLaw.lean#L77-L80

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_ba.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLe
import Definitions.hex_00.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormThetaTranslateValueAtZeroPadicPeriodicStatement
import Definitions.hex_73.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubAbscissaEqOneOfUnitDiscrIntegralChordsStatement
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormTangentDenominatorEqOneOfUnitDiscrDoubleStatement
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelEquationTangentAtLatticeParameterStatement
import Definitions.hex_94.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelChordLawSumAndDifferenceStatement
import Definitions.hex_8f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelTangentLawAtDoubleStatement
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaAddMulSubAtZeroStatement
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaTwoMulAtZeroStatement
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOtherHalfPeriodStatement
import Definitions.hex_f8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateLogNormParallelogramLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaPar
open GlobalTheory.EvenTheta GlobalTheory.ThetaTransl
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ThetaPar.tors_laq {Λ : AddSubgroup ℂ} {t : ℂ} (h : ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ (n : ℂ) * t ∈ Λ) :
    InRationalLattice Λ t := by sorry
