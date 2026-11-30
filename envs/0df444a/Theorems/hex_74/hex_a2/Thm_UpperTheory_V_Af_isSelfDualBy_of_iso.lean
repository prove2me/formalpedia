-- Prove2me | Theorems.hex_74.hex_a2.Thm_UpperTheory_V_Af_isSelfDualBy_of_iso
-- name    : UpperTheory.V.Af.isSelfDualBy_of_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:40:21.012662+00:00
-- url     : https://prove2.me/theorems/74a2dcb2-1ed0-50cc-8289-f76f00e2956c
-- title:
--   Af: is Self Dual By of iso
-- statement:
--   The Af construction uses the is Self Dual By of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SdDefs.lean#L26-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SdDefs.lean#L26-L55

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_6e.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SdDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Neutral.B1 GlobalTheory.CuspRep Formalism.L2.Host
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : ℕ}

theorem UpperTheory.V.Af.isSelfDualBy_of_iso {π π₁ π₂ : TR.CuspSub F a} {χ : HChar F} (B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ)
    (hl : ∀ φ, (∀ ψ, B φ ψ = 0) → φ = 0) (hr : ∀ ψ, (∀ φ, B φ ψ = 0) → ψ = 0)
    (hf : ∀ k φ ψ, B (π.op (.fin k) φ) (π.op (.fin (invT a (Af F) k)) ψ) = B φ ψ)
    (hc : ∀ k φ ψ, B (π.op (.cpt k) φ) (π.op (.cpt k) ψ) = B φ ψ)
    (hX : ∀ X φ ψ, B (π.op (.lie X) φ) ψ + B φ (π.op (.lie (TR.toL (-(Matrix.of X)ᵀ))) ψ) = 0)
    (h₁ : IsInvTOf π π₁) (h₂ : IsTwistOf π₁ χ π₂) (h : π.Iso π₂) : π.IsSelfDualBy χ := by sorry
