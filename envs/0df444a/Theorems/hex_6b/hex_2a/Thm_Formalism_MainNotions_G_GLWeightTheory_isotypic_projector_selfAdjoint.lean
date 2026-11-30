-- Prove2me | Theorems.hex_6b.hex_2a.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_projector_selfAdjoint
-- name    : Formalism.MainNotions.G.GLWeightTheory.isotypic_projector_selfAdjoint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:32:13.660934+00:00
-- url     : https://prove2.me/theorems/6b2a590c-94a6-577c-8fea-ceea39136de0
-- title:
--   GLWeight Theory: isotypic projector self Adjoint
-- statement:
--   The GLWeight Theory construction uses the isotypic projector self Adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectorSelfAdjoint.lean#L74-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectorSelfAdjoint.lean#L74-L97

import Definitions.hex_00.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantIsotypicOrthogonal
import Definitions.hex_99.hex_24.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsotypicStableGlOperator
import Definitions.hex_7c.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorSelfAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.isotypic_projector_selfAdjoint (E : GLOps n K V) (hT : (⨆ mu : Fin n → ℤ, isoSub E mu) = ⊤) (lam : Fin n → ℤ)
    (e : Module.End K V) (he : IsIsoProj E lam e) (B : V →ₗ[K] V →ₗ[K] K)
    (hB : ∀ lam mu : Fin n → ℤ, lam ≠ mu → ∀ x ∈ isoSub E lam, ∀ y ∈ isoSub E mu, B x y = 0) (x y : V) :
    B (e x) y = B x (e y) := by sorry
