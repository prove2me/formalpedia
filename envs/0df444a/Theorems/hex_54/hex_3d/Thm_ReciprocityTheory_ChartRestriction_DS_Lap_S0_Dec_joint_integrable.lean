-- Prove2me | Theorems.hex_54.hex_3d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Dec_joint_integrable
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec.joint_integrable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:41:35.333768+00:00
-- url     : https://prove2.me/theorems/543de0d9-7844-52f2-86ac-cf292325c049
-- title:
--   Dec: joint integrable
-- statement:
--   The Dec construction uses the joint integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/ProductBoundOfFactorBounds.lean#L145-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/ProductBoundOfFactorBounds.lean#L145-L260

import Definitions.hex_60.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_HpkMulVecMulVec
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
import Definitions.hex_a8.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ProductBoundOfFactorBounds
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
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec
open Formalism.QuantumDeterminants

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.Dec.joint_integrable (hIG : IntGStatement) (hIS : IntSStatement)
    (k r : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Mat k r → (H →L[ℂ] H)) (w : H) (d a C : ℝ)
    (Vp : Type) [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    (π : Mat k r → (Vp →L[ℂ] Vp)) (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ)
    (μG μW μN : Measure (Mt k r))
    (hσ : Formalism.MainNotions.S.IsURepOn (UH (Hpk k r)) σ) (hw : ‖w‖ = 1) (hF : IsFdegB μG σ d)
    (hdec : ∀ g ∈ UH (Hpk k r), ‖⟪w, σ g w⟫_ℂ‖ ≤ C * Formalism.FourierDecayAlt.B.gN g ^ (-a))
    (ha : 4 * max (bG k r) (bS k r) < a - 1)
    (hz : inWb k r z) (hT : 0 < Tz k r z) (hπ : Formalism.MainNotions.S.IsURepOn (UWset k r z) π)
    (hG : Formalism.MainNotions.S.IsHaarOn (UH (Hpk k r)) μG) (hW : Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW)
    (hN : Formalism.MainNotions.S.IsHaarOn (Nset k r) μN)
    (x₀ : Mat k r) (hx₀ : x₀ ∈ UH (Hpk k r)) (ξ : Vp) (x : Mat k r) (hx : x ∈ UH (Hpk k r)) :
    Integrable (fun q : Mt k r × (Mt k r × Mt k r) =>
      Formalism.MainNotions.S.eFun μG σ w (Matrix.of q.1) •
        (⟪w, σ (x₀⁻¹ * (Matrix.of q.2.1 * Matrix.of q.2.2 * (x * Matrix.of q.1))) w⟫_ℂ •
          chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of q.2.1) (Matrix.of q.2.2) ξ))
      (μG.prod (μW.prod μN)) := by sorry
