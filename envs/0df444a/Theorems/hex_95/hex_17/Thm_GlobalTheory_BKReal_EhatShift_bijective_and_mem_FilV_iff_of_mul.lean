-- Prove2me | Theorems.hex_95.hex_17.Thm_GlobalTheory_BKReal_EhatShift_bijective_and_mem_FilV_iff_of_mul
-- name    : GlobalTheory.BKReal.EhatShift.bijective_and_mem_FilV_iff_of_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:18.639635+00:00
-- url     : https://prove2.me/theorems/9517217a-c440-5561-9b85-7f2691de3d45
-- title:
--   Ehat Shift: bijective and mem Fil V iff of mul
-- statement:
--   The Ehat Shift construction uses the bijective and mem Fil V iff of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EisensteinMulBijectiveShiftsFiltrationV.lean#L137-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EisensteinMulBijectiveShiftsFiltrationV.lean#L137-L161

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdealPowerMembershipDivisible
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_9d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinMulBijectiveShiftsFiltrationV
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
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.EhatShift
variable {l : ℕ} [Fact l.Prime] {Pl : LocPrime l}
    {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]

theorem GlobalTheory.BKReal.EhatShift.bijective_and_mem_FilV_iff_of_mul (K : FinExt l) (ξ : Pl.R.BdR) (hu : IsUnit ξ)
    (hF : ∀ (j : ℤ) (x : Pl.R.BdR), x ∈ (Pl.PD K).Fil j ↔ ξ * x ∈ (Pl.PD K).Fil (j + 1))
    (f : V ⊗[ℚ_[l]] Pl.R.BdR →+ V ⊗[ℚ_[l]] Pl.R.BdR) (hf : ∀ v c, f (v ⊗ₜ[ℚ_[l]] c) = v ⊗ₜ[ℚ_[l]] (ξ * c)) :
    Function.Bijective f ∧ ∀ (y : V ⊗[ℚ_[l]] Pl.R.BdR) (j : ℤ),
      y ∈ FilV (Pl.PD K) (LL := LL) (V := V) j ↔ f y ∈ FilV (Pl.PD K) (LL := LL) (V := V) (j + 1) := by sorry
