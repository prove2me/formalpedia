-- Prove2me | Theorems.hex_70.hex_b4.Thm_ReciprocityTheory_ChartRestriction_DS_adjB_star_Kset
-- name    : ReciprocityTheory.ChartRestriction.DS.adjB_star_Kset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:49:02.291161+00:00
-- url     : https://prove2.me/theorems/70b44ccc-d1a9-5973-ba61-5314fe19d9c0
-- title:
--   DS: adj B star Kset
-- statement:
--   The DS construction uses the adj B star Kset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/OccDAdjB.lean#L160-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/OccDAdjB.lean#L160-L172

import Definitions.hex_7f.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjA
import Definitions.hex_e7.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDTensKStable
import Definitions.hex_49.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.adjB_star_Kset {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) : kᴴ ∈ Kset ε := by sorry
