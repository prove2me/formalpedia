-- Prove2me | Theorems.hex_d3.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_integrand_aesm
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.integrand_aesm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:50:24.306543+00:00
-- url     : https://prove2.me/theorems/d3da5574-12ba-5f78-b10a-bd487e947c5a
-- title:
--   A: integrand aesm
-- statement:
--   The A construction uses the integrand aesm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/Integrand.lean#L24-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/Integrand.lean#L24-L51

import Definitions.hex_34.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_IntegrandA
import Definitions.hex_38.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_Integrand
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
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ} {Vp : Type*} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.integrand_aesm (hCW : ClosedW) (hCN : ClosedN) {z : Fin (2 * r + k + 1) → ℂ} (c : Fin r → ℂ)
    {π : Lap.Mat k r → (Vp →L[ℂ] Vp)} (hπ : Formalism.MainNotions.S.IsURepOn (UWset k r z) π)
    {μW μN : Measure (Mt k r)} (hW : Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW) (hN : Formalism.MainNotions.S.IsHaarOn (Nset k r) μN)
    {f : Lap.Mat k r → ℂ} (hf : ContinuousOn f (UH (Hpk k r))) (ξ : Vp) {x : Lap.Mat k r}
    (hx : x ∈ UH (Hpk k r)) :
    AEStronglyMeasurable (fun p : Mt k r × Mt k r => f (Matrix.of p.1 * Matrix.of p.2 * x) •
      Lap.chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ) (μW.prod μN) := by sorry
