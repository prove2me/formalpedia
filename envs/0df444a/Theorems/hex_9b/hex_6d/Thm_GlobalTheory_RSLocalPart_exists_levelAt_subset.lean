-- Prove2me | Theorems.hex_9b.hex_6d.Thm_GlobalTheory_RSLocalPart_exists_levelAt_subset
-- name    : GlobalTheory.RSLocalPart.exists_levelAt_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:11:14.135957+00:00
-- url     : https://prove2.me/theorems/9b6d9272-bb79-5bfd-b319-69db27efc862
-- title:
--   RSLocal Part: exists level At subset
-- statement:
--   The RSLocal Part construction uses the exists level At subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralUnipotentCellPosLtTopContinuous.lean#L213-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralUnipotentCellPosLtTopContinuous.lean#L213-L279

import Mathlib
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MirSet
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CellDec GlobalTheory.RSTheta GlobalTheory.ThetaPoisson
  GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic
open scoped ComplexConjugate nonZeroDivisors ENNReal Pointwise ComplexOrder
open GlobalTheory GlobalTheory.RSLocalPart
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.RSLocalPart.exists_levelAt_subset (S : Finset (HeightOneSpectrum (𝓞 E))) (U : Subgroup (GL (Fin a) (Af E)))
    (hU : IsOpen (U : Set (GL (Fin a) (Af E)))) (hw : ∀ w ∉ S, ∀ k ∈ GlobalTheory.LFun.KGL w a, locGL E a w k ∈ U) :
    ∃ J : (FractionalIdeal (𝓞 E)⁰ E)ˣ, (∀ v ∈ S, 0 < FractionalIdeal.count E v (J : FractionalIdeal (𝓞 E)⁰ E)) ∧
      (∀ v ∉ S, FractionalIdeal.count E v (J : FractionalIdeal (𝓞 E)⁰ E) = 0) ∧ levelAt a S J ⊆ U := by sorry
