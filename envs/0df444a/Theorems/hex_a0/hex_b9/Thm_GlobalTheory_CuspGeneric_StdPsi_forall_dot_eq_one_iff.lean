-- Prove2me | Theorems.hex_a0.hex_b9.Thm_GlobalTheory_CuspGeneric_StdPsi_forall_dot_eq_one_iff
-- name    : GlobalTheory.CuspGeneric.StdPsi.forall_dot_eq_one_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:44:02.010159+00:00
-- url     : https://prove2.me/theorems/a0b9f8c8-f1d3-5ae1-b098-c281e127579c
-- title:
--   Std Psi: forall dot eq one iff
-- statement:
--   The Std Psi construction uses the forall dot eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodicEqZeroOfFourierCoefficientsZero.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodicEqZeroOfFourierCoefficientsZero.lean#L36-L52

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_e5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfCoefficientsSeparatingCharactersEqZero
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainMassOneCocompactLatticeStatement
import Definitions.hex_ab.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralFundamentalDomainEqMassMulAverageStatement
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodicEqZeroOfFourierCoefficientsZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.CuspGeneric
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι]

theorem GlobalTheory.CuspGeneric.StdPsi.forall_dot_eq_one_iff {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) (x : ι → Ad E) :
    (∀ ξ : ι → E, ψ (-dot ξ x) = 1) ↔ x ∈ ratV E ι := by sorry
