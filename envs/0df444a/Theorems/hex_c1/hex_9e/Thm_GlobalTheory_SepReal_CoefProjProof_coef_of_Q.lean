-- Prove2me | Theorems.hex_c1.hex_9e.Thm_GlobalTheory_SepReal_CoefProjProof_coef_of_Q
-- name    : GlobalTheory.SepReal.CoefProjProof.coef_of_Q
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:58:10.074809+00:00
-- url     : https://prove2.me/theorems/c19e50ac-45ed-5fa9-9a7a-32ec446331f3
-- title:
--   Coef Proj Proof: coef of Q
-- statement:
--   The Coef Proj Proof construction uses the coef of Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoefficientProjection.lean#L235-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoefficientProjection.lean#L235-L296

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
noncomputable section
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.CoefProjProof
open GlobalTheory.SepReal.UnitaryMatrixFamily
variable {n : ℕ} {ε' : Fin n → Bool} {H' K : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem GlobalTheory.SepReal.CoefProjProof.coef_of_Q (σ : Mat n → (H' →L[ℂ] H')) (ρ : Mat n → (K →L[ℂ] K)) (d : ℝ) (w : H') (Q : K →L[ℂ] K)
    (hσ : IsURepOn (UJset ε') σ) (hfd : IsFdeg (muG ε') σ d) (hρ : IsURepOn (UJset ε') ρ)
    (hi : Integrable (fun h => ⟪w, σ (umat h) w⟫_ℂ) (muG ε'))
    (hQ : ∀ x y, ⟪y, Q x⟫_ℂ = (d : ℂ) * ∫ h, star ⟪w, σ (umat h) w⟫_ℂ * ⟪y, ρ (umat h) x⟫_ℂ ∂muG ε')
    (x : K) (g : UJ ε') : ⟪Q x, ρ (umat g) (Q x)⟫_ℂ = ⟪w, σ (umat g) w⟫_ℂ * ⟪x, Q x⟫_ℂ := by sorry
