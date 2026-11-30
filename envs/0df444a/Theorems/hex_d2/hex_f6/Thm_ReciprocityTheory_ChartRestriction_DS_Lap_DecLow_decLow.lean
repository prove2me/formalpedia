-- Prove2me | Theorems.hex_d2.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_DecLow_decLow
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.DecLow.decLow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:44:45.331167+00:00
-- url     : https://prove2.me/theorems/d2f62420-e77a-5ba9-bb43-d97751f4bb39
-- title:
--   Dec Low: dec Low
-- statement:
--   The Dec Low construction uses the dec Low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/BesselVectors/DecLow.lean#L18-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/BesselVectors/DecLow.lean#L18-L87

import Definitions.hex_4c.hex_d3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RangeDatumEmbedding
import Definitions.hex_eb.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroTop
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Definitions.hex_68.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndep
import Definitions.hex_a1.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_DecLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.DecLow

theorem ReciprocityTheory.ChartRestriction.DS.Lap.DecLow.decLow (k r : ℕ) (hk : 1 ≤ k) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ) (h : ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mat k r → (H →L[ℂ] H))
    (hlamR : Formalism.QuantumDeterminants.IsHCParam lam) (hDS : Formalism.MainNotions.S.IsDSHpk k r ε lam σ)
    (hgapAt : Formalism.QuantumDeterminants.GapAtLeast ε lam h) (hh : 120 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 ≤ h)
    (P : Mat k r) (hP : Formalism.MainNotions.S.IsCayleyU k r ε P) (w₁ w₂ : H)
    (h₁ : w₁ ∈ Formalism.MainNotions.S.lowKSub ε lam (fun g => σ (P⁻¹ * g * P)))
    (h₂ : w₂ ∈ Formalism.MainNotions.S.lowKSub ε lam (fun g => σ (P⁻¹ * g * P))) :
    ∃ C : ℝ, ∀ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r),
      ‖⟪w₂, σ x w₁⟫_ℂ‖ ≤ C * Formalism.FourierDecayAlt.B.gN x ^ (-(h / (8 * Real.sqrt (2 * ((r : ℝ) + 1))))) := by sorry
