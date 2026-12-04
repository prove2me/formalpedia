-- Prove2me | Theorems.hex_aa.hex_ea.Thm_GlobalTheory_WeilDeligne_LabDual_rootsBar_lab_lpDual
-- name    : GlobalTheory.WeilDeligne.LabDual.rootsBar_lab_lpDual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:14.297292+00:00
-- url     : https://prove2.me/theorems/aaeaf1f9-f277-5245-b2d2-c14b814892e4
-- title:
--   Lab Dual: roots Bar lab lp Dual
-- statement:
--   The Lab Dual construction uses the roots Bar lab lp Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharpolyDualTamePart.lean#L96-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharpolyDualTamePart.lean#L96-L110

import Mathlib
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_e1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyDualTamePart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.CyclotomicNorms Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.LabDual
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GlobalTheory.WeilDeligne.LabDual.rootsBar_lab_lpDual : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E))
    (h : IsPlaceOver A w) (g : ℕ) [Fact g.Prime] (τ : Fbar g →* ℂ) (γ : G E Ω), ∀ x : WD h,
    rootsBar (WD.lab τ γ (WD.lpDual x)) = (rootsBar (WD.lab τ γ x)).map (·⁻¹) := by sorry
