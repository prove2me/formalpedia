-- Prove2me | Theorems.hex_8a.hex_10.Thm_GlobalTheory_BKReal_IBInj_eq_zero_of_forall_dvd
-- name    : GlobalTheory.BKReal.IBInj.eq_zero_of_forall_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:41.338488+00:00
-- url     : https://prove2.me/theorems/8a10f9a8-85dc-52b9-9882-68a37e2b4666
-- title:
--   IBInj: eq zero of forall dvd
-- statement:
--   The IBInj construction uses the eq zero of forall dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EmbeddingProductSeriesToTensorBcrisInjectiveFinE.lean#L105-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EmbeddingProductSeriesToTensorBcrisInjectiveFinE.lean#L105-L112

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_08.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddCrisToOD
import Definitions.hex_f7.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLPowIHatToHatSSubDvd
import Definitions.hex_d8.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdOfForallNearOD
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdealPowerMembershipDivisible
import Definitions.hex_0c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLastMaxOfMem
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_bd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingProductSeriesToTensorBcrisInjectiveFinE
import Theorems.hex_e3.hex_5d.Thm_Reformulated_AutPerF_Acris_eq_zero_of_forall_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.IBInj
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e] {O K : Type} [CommRing O]
  [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K]
  [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] [CompleteSpace K]
omit [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NeZero e] [CompleteSpace K]

theorem GlobalTheory.BKReal.IBInj.eq_zero_of_forall_dvd (x : Ahat O K l e) (h : ∀ n : ℕ, ∃ y, x = Ehat O K l e ^ n * y) : x = 0 := by sorry
