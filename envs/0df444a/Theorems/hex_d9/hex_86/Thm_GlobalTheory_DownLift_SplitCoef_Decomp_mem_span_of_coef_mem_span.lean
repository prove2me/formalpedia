-- Prove2me | Theorems.hex_d9.hex_86.Thm_GlobalTheory_DownLift_SplitCoef_Decomp_mem_span_of_coef_mem_span
-- name    : GlobalTheory.DownLift.SplitCoef.Decomp.mem_span_of_coef_mem_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:36:34.21967+00:00
-- url     : https://prove2.me/theorems/d986f2fc-9701-5b06-8b7f-61589c8fb035
-- title:
--   Decomp: mem span of coef mem span
-- statement:
--   The Decomp construction uses the mem span of coef mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionMemSpanOfCoefficientSpan.lean#L112-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionMemSpanOfCoefficientSpan.lean#L112-L145

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_b9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceInvariantFormsSeparateThetaFunctionsStatement
import Definitions.hex_bd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaCoefficientIsSchwartzBruhatUniformSplitStatement
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_89.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionMemSpanOfCoefficientSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitCoef GlobalTheory.DownLift.SplitCoef.Decomp
variable {D : D7}

theorem GlobalTheory.DownLift.SplitCoef.Decomp.mem_span_of_coef_mem_span : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D), IsStdChar D ψ (-1) → ∀ a : AE D, IsSplitIdem D a → ∀ f : WO S T → ℂ, IsThetaFunO ψ S T f → ∀ 𝒢 𝒯 : Set (WO S T → ℂ), (∀ φ ∈ 𝒯, IsThetaFunO ψ S T φ) → (∀ Ψ ∈ 𝒢, ∀ x₁, IsHalf a x₁ → ∃ φ ∈ Submodule.span ℂ 𝒯, ∀ ℓ, InvForm ψ S T a ℓ → ∀ x, IsHalf a x → ℓ (heisO ψ S T x φ) = Ψ x * ℓ (heisO ψ S T x₁ f)) → (∀ ℓ, InvForm ψ S T a ℓ → coef ψ S T a ℓ f ∈ Submodule.span ℂ 𝒢) → f ∈ Submodule.span ℂ 𝒯 := by sorry
