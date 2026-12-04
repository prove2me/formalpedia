-- Prove2me | Theorems.hex_94.hex_df.Thm_GlobalTheory_MatrixCoeffAgree_coeff_exp_eq
-- name    : GlobalTheory.MatrixCoeffAgree.coeff_exp_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:07:26.33249+00:00
-- url     : https://prove2.me/theorems/94df8bdf-d342-5b21-b7b2-8f807bcdec95
-- title:
--   Matrix Coeff Agree: coeff exp eq
-- statement:
--   The Matrix Coeff Agree construction uses the coeff exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmoothIntertwinerExtension.lean#L126-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmoothIntertwinerExtension.lean#L126-L175

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_PolarJmConjTranspose
import Definitions.hex_fa.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothIntertwinerExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.MatrixCoeffAgree
open scoped ContDiff
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {π : Matrix (Fin n) (Fin n) ℂ → (V →L[ℂ] V)}

theorem GlobalTheory.MatrixCoeffAgree.coeff_exp_eq (hHC : GlobalTheory.Published.HarishChandraAnalyticity) (hρ : IsAdmRep ε ρ) (hπ : IsAdmRep ε π)
    (hGK : IsGKSub ε ρ (kFinVec ε ρ))
    (hsm : ∀ v, IsKFin ε π v → Formalism.QuantumDeterminants.SmoothOnH (Jm ε) (fun g => π g v)) (T : H →ₗ[ℂ] V)
    (hT : ∀ y, IsKFin ε ρ y → IsKFin ε π (T y))
    (hL : ∀ X ∈ lieSet ε, ∀ y, IsKFin ε ρ y → T (dRep ρ X y) = dRep π X (T y)) {a : H} {w : V}
    (ha : IsKFin ε ρ a) (hw : IsKFin ε π w) (hpair : ∀ y, IsKFin ε ρ y → ⟪a, y⟫_ℂ = ⟪w, T y⟫_ℂ)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieSet ε) {y : H} (hy : IsKFin ε ρ y) (t : ℝ) :
    ⟪a, ρ (NormedSpace.exp (t • X)) y⟫_ℂ = ⟪w, π (NormedSpace.exp (t • X)) (T y)⟫_ℂ := by sorry
