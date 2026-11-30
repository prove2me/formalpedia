-- Prove2me | Theorems.hex_7a.hex_b6.Thm_GlobalTheory_SepReal_CoefProjProof_extend
-- name    : GlobalTheory.SepReal.CoefProjProof.extend
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:58:07.856659+00:00
-- url     : https://prove2.me/theorems/7ab6e8cc-dbbf-5657-b195-69978c535b46
-- title:
--   Coef Proj Proof: extend
-- statement:
--   The Coef Proj Proof construction uses the extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoefficientProjection.lean#L170-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoefficientProjection.lean#L170-L210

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

theorem GlobalTheory.SepReal.CoefProjProof.extend (σ : Mat n → (H' →L[ℂ] H')) (ρ : Mat n → (K →L[ℂ] K)) (w : H') (ξ : K)
    (hσ : IsURepOn (UJset ε') σ) (hirr : IsIrredOn (UJset ε') σ) (hρ : IsURepOn (UJset ε') ρ) (hw : ‖w‖ = 1)
    (hξ : ∀ g : UJ ε', ⟪ξ, ρ (umat g) ξ⟫_ℂ = ⟪w, σ (umat g) w⟫_ℂ * ⟪ξ, ξ⟫_ℂ) :
    ∃ j : H' →L[ℂ] K, (∀ h ∈ UJset ε', ∀ a, j (σ h a) = ρ h (j a)) ∧ j w = ξ := by sorry
