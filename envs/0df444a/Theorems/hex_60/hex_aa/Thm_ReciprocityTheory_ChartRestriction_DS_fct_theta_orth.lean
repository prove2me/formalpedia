-- Prove2me | Theorems.hex_60.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_fct_theta_orth
-- name    : ReciprocityTheory.ChartRestriction.DS.fct_theta_orth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:55:35.482802+00:00
-- url     : https://prove2.me/theorems/60aa3a49-693f-583f-bc21-ea41719dcbd7
-- title:
--   DS: fct theta orth
-- statement:
--   The DS construction uses the fct theta orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FunctA.lean#L206-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FunctA.lean#L206-L215

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open CompactHaarProbability
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}

theorem ReciprocityTheory.ChartRestriction.DS.fct_theta_orth (hP : IsPsiFor ε lam T Ψ) {r : L2 ε}
    (horth : ∀ b, ⟪uniformisationL2 ε Ψ v₀ b, r⟫_ℂ = 0) (e p q : T.V) :
    ⟪uniformisationL2 ε Ψ v₀ q, fctTheta T r e p⟫_ℂ = 0 := by sorry
