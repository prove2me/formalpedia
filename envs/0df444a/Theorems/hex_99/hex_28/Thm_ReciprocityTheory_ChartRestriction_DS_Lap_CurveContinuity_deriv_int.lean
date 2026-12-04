-- Prove2me | Theorems.hex_99.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_deriv_int
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.deriv_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T14:35:14.388876+00:00
-- url     : https://prove2.me/theorems/9928dec6-fb29-58a7-ad95-6d605448ca47
-- title:
--   Curve Continuity: deriv int
-- statement:
--   The Curve Continuity construction uses the deriv int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/IntOfBound.lean#L42-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/IntOfBound.lean#L42-L125

import Definitions.hex_93.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {μW μN : Measure (Mt k r)}
variable {u : Fin k → ℝ} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
  {c : Fin r → ℂ} {π : Mat k r → (Vp →L[ℂ] Vp)}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.deriv_int {ε : Fin (2 * r + k + 1) → Bool} {P : Mat k r} (hP : Formalism.MainNotions.S.IsCayley k r ε P)
    (hB : IsBData z c u π μW μN) {x : Mat k r} (hx : x ∈ UH (Hpk k r)) (ξ : Vp) (a : ℝ)
    (hb : S0.bS k r < a - 1) (F : Mat k r → ℂ) (hF : Formalism.REAL.SmoothOnG ε F) (C0 : ℝ)
    (hC0 : ∀ g ∈ UJset ε, ‖F g‖ ≤ C0 * frob g ^ (1 - a))
    (X : Mat k r) (hX : Formalism.REAL.inG ε X) (CX : ℝ)
    (hCX : ∀ g ∈ UJset ε, ‖Formalism.REAL.Rd X F g‖ ≤ CX * frob g ^ (1 - a)) :
    Integrable (fun p : Mt k r × Mt k r => Formalism.REAL.Rd X F (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹) •
        chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ) (μW.prod μN) ∧
    HasDerivAt (fun t : ℝ => ∫ p : Mt k r × Mt k r,
        F (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹ * NormedSpace.exp ((t : ℂ) • X)) •
          chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ ∂(μW.prod μN))
      (∫ p : Mt k r × Mt k r, Formalism.REAL.Rd X F (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹) •
        chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ ∂(μW.prod μN)) 0 := by sorry
