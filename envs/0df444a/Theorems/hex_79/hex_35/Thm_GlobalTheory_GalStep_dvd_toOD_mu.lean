-- Prove2me | Theorems.hex_79.hex_35.Thm_GlobalTheory_GalStep_dvd_toOD_mu
-- name    : GlobalTheory.GalStep.dvd_toOD_mu
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:30:23.027076+00:00
-- url     : https://prove2.me/theorems/79353620-aaf8-5550-b697-55441c72de68
-- title:
--   Gal Step: dvd to OD mu
-- statement:
--   The Gal Step construction uses the dvd to OD mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TaylorFormulaPiInvPrimeModEisensteinPow.lean#L38-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TaylorFormulaPiInvPrimeModEisensteinPow.lean#L38-L49

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_3b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HatOfInvariantSeries
import Definitions.hex_08.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddCrisToOD
import Definitions.hex_d8.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdOfForallNearOD
import Definitions.hex_da.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorFormulaPiInvPrimeModEisensteinPow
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
open GlobalTheory GlobalTheory.GalStep
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O]
variable [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {K : Type} [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
variable (O K)

theorem GlobalTheory.GalStep.dvd_toOD_mu (ϖ : PiSys l e) (g : ↥(GK (ϖ.field a))) :
    ϖ.iAl O K (EIn l e _) ∣ toOD l O (1 ⊗ₜ ϖ.mu g) := by sorry
