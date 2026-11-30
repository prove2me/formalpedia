-- Prove2me | Theorems.hex_cf.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_schur_GV
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.schur_GV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:55:54.24504+00:00
-- url     : https://prove2.me/theorems/cf07dd66-c425-56b8-b8b0-e269087cd533
-- title:
--   Mult1: schur GV
-- statement:
--   The Mult1 construction uses the schur GV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L497-L519
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSchurGA.lean#L497-L519

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_26.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurGA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.schur_GV [CompleteSpace H] [Nontrivial H] {μ : Measure (Mt k r)} (hμ : IsHaarOn (GV k r) μ)
    {σ : Mat k r → (H →L[ℂ] H)} (hU : Formalism.MainNotions.S.IsURepOn (GV k r) σ) (hI : Formalism.MainNotions.S.IsIrredOn (GV k r) σ)
    (hS : ∀ v w : H, MemLp (fun g : Mt k r => ⟪w, σ (Matrix.of g) v⟫_ℂ) 2 μ) :
    ∃ d : ℝ, 0 < d ∧ ∀ v w v' w' : H,
      Integrable (fun g : Mt k r => ⟪w, σ (Matrix.of g) v⟫_ℂ * star ⟪w', σ (Matrix.of g) v'⟫_ℂ) μ ∧
      ∫ g : Mt k r, ⟪w, σ (Matrix.of g) v⟫_ℂ * star ⟪w', σ (Matrix.of g) v'⟫_ℂ ∂μ =
        ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ) := by sorry
