-- Prove2me | Theorems.hex_5e.hex_a6.Thm_GlobalTheory_GKPort_Closure_form_prop
-- name    : GlobalTheory.GKPort.Closure.form_prop
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:41.446696+00:00
-- url     : https://prove2.me/theorems/5ea68bd2-e921-54de-8cf2-761e31703169
-- title:
--   Closure: form prop
-- statement:
--   The Closure construction uses the form prop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfinitesimalEquivalenceUnitaryGroupPQ.lean#L553-L632
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InfinitesimalEquivalenceUnitaryGroupPQ.lean#L553-L632

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_b2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectors
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsUnitaryRepStableConjSkewAdjoint
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_4a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalEquivalenceUnitaryGroupPQ
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.GKPort GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)} {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)}

theorem GlobalTheory.GKPort.Closure.form_prop [Nontrivial H₁] (hU₁ : IsURepOn (UJset ε) σ₁) (hI₁ : IsIrredOn (UJset ε) σ₁)
    (hU₂ : IsURepOn (UJset ε) σ₂) (hI₂ : IsIrredOn (UJset ε) σ₂) (T : H₁ →ₗ[ℂ] H₂)
    (hTf : ∀ v, IsKFin ε σ₁ v → IsKFin ε σ₂ (T v))
    (hinj : ∀ v, IsKFin ε σ₁ v → T v = 0 → v = 0)
    (hK : ∀ k ∈ Kset ε, ∀ v, IsKFin ε σ₁ v → T (σ₁ k v) = σ₂ k (T v))
    (hL : ∀ X ∈ lieSet ε, ∀ v, IsKFin ε σ₁ v → T (dRep σ₁ X v) = dRep σ₂ X (T v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v w, IsKFin ε σ₁ v → IsKFin ε σ₁ w → ⟪T v, T w⟫_ℂ = (c : ℂ) * ⟪v, w⟫_ℂ := by sorry
