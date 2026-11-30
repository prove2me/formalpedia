-- Prove2me | Theorems.hex_c6.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_exists_derived
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.exists_derived
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:10:47.02115+00:00
-- url     : https://prove2.me/theorems/c69bc460-bb54-5ce9-87f2-3e5d4c290c49
-- title:
--   Evaluation Equivalence: exists derived
-- statement:
--   The Evaluation Equivalence construction uses the exists derived property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/BlockEmbeddingSkewHermitian.lean#L163-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/BlockEmbeddingSkewHermitian.lean#L163-L218

import Definitions.hex_97.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SIntEquiv
import Definitions.hex_fb.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_BasePointPsiExpFormula
import Definitions.hex_a5.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Central
import Definitions.hex_7b.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHC
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_31.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_BlockEmbeddingSkewHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N TransportGeo
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.exists_derived {u : Fin k → ℝ} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
    (ρ : Matrix (Fin k) (Fin k) ℂ → (Vp →L[ℂ] Vp)) (hρ : Formalism.MainNotions.S.IsHCTypeU k u ρ) :
    ∃ dρ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Module.End ℂ Vp,
      (∀ A : Matrix (Fin k) (Fin k) ℂ, Aᴴ = -A → ∀ v, HasDerivAt
        (fun t : ℝ => ρ (NormedSpace.exp ((t : ℂ) • A)) v) (dρ A v) 0) ∧
      ∀ (x : ℂ) (ζ : Vp), Capelli.capelliC (fun i j => dρ (Matrix.single i j 1)) x ζ =
        (∏ j : Fin k, (x + ((u j : ℝ) : ℂ) - ((k : ℂ) - 1) / 2)) • ζ := by sorry
