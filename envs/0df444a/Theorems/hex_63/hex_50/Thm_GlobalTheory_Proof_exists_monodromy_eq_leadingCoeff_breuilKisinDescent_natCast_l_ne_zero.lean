-- Prove2me | Theorems.hex_63.hex_50.Thm_GlobalTheory_Proof_exists_monodromy_eq_leadingCoeff_breuilKisinDescent_natCast_l_ne_zero
-- name    : GlobalTheory.Proof.exists_monodromy_eq_leadingCoeff_breuilKisinDescent.natCast_l_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:23:51.797131+00:00
-- url     : https://prove2.me/theorems/63508230-4b37-5d08-af42-c373a0aa31a8
-- title:
--   exists monodromy eq leading Coeff breuil Kisin Descent: nat Cast l ne zero
-- statement:
--   The exists monodromy eq leading Coeff breuil Kisin Descent construction uses the nat Cast l ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonodromyEqLeadingCoeffBreuilKisinDescent.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMonodromyEqLeadingCoeffBreuilKisinDescent.lean#L21-L23

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_11.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulPowMemSpanPowSmulTop
import Definitions.hex_e6.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentOperatorPreservesLatticeStatement
import Definitions.hex_0d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinIntegralityComputationStatement
import Definitions.hex_f1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyMemRangeOfInvariantVectorStatement
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinZetaFineBoundSecondBasisStatement
import Definitions.hex_88.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemTameDescentClassEqOfPowMemStatement
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonodromyEqLeadingCoeffBreuilKisinDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.exists_monodromy_eq_leadingCoeff_breuilKisinDescent
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
omit [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]

theorem GlobalTheory.Proof.exists_monodromy_eq_leadingCoeff_breuilKisinDescent.natCast_l_ne_zero : (l : K) ≠ 0 := by sorry
