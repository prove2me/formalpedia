-- Prove2me | Theorems.hex_69.hex_c4.Thm_GlobalTheory_SepReal_CoefProjProof_weak_exists
-- name    : GlobalTheory.SepReal.CoefProjProof.weak_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:58:09.686907+00:00
-- url     : https://prove2.me/theorems/69c418c9-8898-54b8-8723-dda078b1eec7
-- title:
--   Coef Proj Proof: weak exists
-- statement:
--   The Coef Proj Proof construction uses the weak exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoefficientProjection.lean#L83-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoefficientProjection.lean#L83-L113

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

theorem GlobalTheory.SepReal.CoefProjProof.weak_exists (σ : Mat n → (H' →L[ℂ] H')) (ρ : Mat n → (K →L[ℂ] K)) (d : ℝ) (w : H')
    (hσ : IsURepOn (UJset ε') σ) (hρ : IsURepOn (UJset ε') ρ)
    (hi : Integrable (fun h => ⟪w, σ (umat h) w⟫_ℂ) (muG ε')) :
    ∃ Q : K →L[ℂ] K, ∀ x y, ⟪y, Q x⟫_ℂ =
      (d : ℂ) * ∫ h, star ⟪w, σ (umat h) w⟫_ℂ * ⟪y, ρ (umat h) x⟫_ℂ ∂muG ε' := by sorry
