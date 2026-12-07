-- Prove2me | Theorems.hex_6e.hex_b4.Thm_GlobalTheory_GalStep_taylor_iD_mod_ED
-- name    : GlobalTheory.GalStep.taylor_iD_mod_ED
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:31:03.104084+00:00
-- url     : https://prove2.me/theorems/6eb411e3-799b-5c7b-8ad8-2b9c6e836fc3
-- title:
--   Gal Step: taylor i D mod ED
-- statement:
--   The Gal Step construction uses the taylor i D mod ED property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TaylorFormulaPiInvPrimeModEisensteinPow.lean#L167-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TaylorFormulaPiInvPrimeModEisensteinPow.lean#L167-L186

import Mathlib
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_3b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HatOfInvariantSeries
import Definitions.hex_08.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddCrisToOD
import Definitions.hex_d8.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdOfForallNearOD
import Definitions.hex_da.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorFormulaPiInvPrimeModEisensteinPow
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL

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

theorem GlobalTheory.GalStep.taylor_iD_mod_ED : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] [TameDescentExponentData K l e a] [CompleteSpace K] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) (g : GQ l), g ∈ GK (ϖ.field a) → ∀ f : ZMod a → K⟦X⟧, (∀ τ, f τ ∈ invL l (S O K e)) → ∀ R : ℕ, GlobalTheory.GalStep.galOD O g (ϖ.iD t K (fun τ => GlobalTheory.GalStep.hatR O (f τ))) - ∑ i ∈ Finset.range R, toOD l O (1 ⊗ₜ ϖ.mu g) ^ i * Ring.inverse (i.factorial : OD l O) * ϖ.iD t K (fun τ => GlobalTheory.GalStep.hatR O (descN K i (f τ))) ∈ Ideal.span {GlobalTheory.GalStep.ED K t ϖ ^ R} := by sorry
