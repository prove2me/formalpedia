-- Prove2me | Theorems.hex_c3.hex_e1.Thm_CompanionTheory_PlaceDict_lift
-- name    : CompanionTheory.PlaceDict.lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:50:36.922674+00:00
-- url     : https://prove2.me/theorems/c3e1d675-bd95-41b1-b264-22d7efce2064
-- title:
--   Place Dict: lift
-- statement:
--   The Place Dict construction uses the lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/HeckeStandardModules/ExistsCen.lean#L115-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/HeckeStandardModules/ExistsCen.lean#L115-L190

import Mathlib
import Definitions.hex_e5.hex_a9.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsCen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise
noncomputable section
open CompanionTheory CompanionTheory.PlaceDict
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]

theorem CompanionTheory.PlaceDict.lift [IsGalois E Ω] (L : IntermediateField E Ω) [FiniteDimensional E L] [Normal E L] (Q : Ideal (𝓞 Ω))
    [hQ : Q.IsMaximal] (τ : L ≃ₐ[E] L) (θ : 𝓞 Ω ⧸ Q →+* 𝓞 Ω ⧸ Q)
    (hτ : ∀ x : 𝓞 L, Ideal.Quotient.mk Q (algebraMap (𝓞 L) (𝓞 Ω) (τ • x)) =
      θ (Ideal.Quotient.mk Q (algebraMap (𝓞 L) (𝓞 Ω) x))) :
    ∃ φ : Ω ≃ₐ[E] Ω, AlgEquiv.restrictNormalHom L φ = τ ∧
      ∀ b : 𝓞 Ω, Ideal.Quotient.mk Q (φ • b) = θ (Ideal.Quotient.mk Q b) := by sorry
