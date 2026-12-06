-- Prove2me | Theorems.hex_b6.hex_8c.Thm_P2M_GlobalTheory_QLog_Chart_subst___eq_inL_mul_inR_b2546049cf41
-- name    : P2M_GlobalTheory_QLog_Chart_subst___eq_inL_mul_inR_b2546049cf41
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:09.857882+00:00
-- url     : https://prove2.me/theorems/b68c5a95-d2e9-5b15-a8fa-1e4377ffbb95
-- title:
--   P2 M Global Theory QLog Chart subst   eq in L mul in R b2546049cf41: P2 M Global Theory QLog Chart subst   eq in L mul in R b2546049cf41
-- statement:
--   The P2 M Global Theory QLog Chart subst   eq in L mul in R b2546049cf41 construction uses the P2 M Global Theory QLog Chart subst   eq in L mul in R b2546049cf41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstGroupLawEqMulOfDualTateCharacter.lean#L16-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstGroupLawEqMulOfDualTateCharacter.lean#L16-L36

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_fa.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalChartEvalSquareProperties
import Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerTensorStatement
import Definitions.hex_6a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstGroupLawEqMulOfDualTateCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
open TensorProduct
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.Chart

theorem P2M_GlobalTheory_QLog_Chart_subst___eq_inL_mul_inR_b2546049cf41 : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d)
    (χ : G.dual.Tate) (u : MvPowerSeries (Fin d) O), (∀ n, c.ev n u = charElem χ n) →
    subst c.μ u = inL u * inR u := by sorry

alias «GlobalTheory».«QLog».«Chart».«subst_μ_eq_inL_mul_inR» := P2M_GlobalTheory_QLog_Chart_subst___eq_inL_mul_inR_b2546049cf41
