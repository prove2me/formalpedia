-- Prove2me | Theorems.hex_66.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_actM_mem_perpPerp
-- name    : ReciprocityTheory.ChartRestriction.DS.UnitB.actM_mem_perpPerp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:57:38.611162+00:00
-- url     : https://prove2.me/theorems/668b98ac-dcf2-56d4-8f4f-bdcfc19356a7
-- title:
--   Unit B: act M mem perp Perp
-- statement:
--   The Unit B construction uses the act M mem perp Perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L110-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L110-L126

import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_f7.hex_5b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitB
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.UnitB.actM_mem_perpPerp (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (V : Submodule ℂ D)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) {v : D} (hv : v ∈ perpPerp ε σ V) :
    actM E X v ∈ perpPerp ε σ V := by sorry
