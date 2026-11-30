-- Prove2me | Theorems.hex_6b.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_cf_inj
-- name    : ReciprocityTheory.ChartRestriction.DS.UnitB.cf_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:03:48.017622+00:00
-- url     : https://prove2.me/theorems/6b7c9ccc-7450-5cac-a57e-dad81f8cac88
-- title:
--   Unit B: cf inj
-- statement:
--   The Unit B construction uses the cf inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L142-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L142-L160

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

theorem ReciprocityTheory.ChartRestriction.DS.UnitB.cf_inj (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {V : Submodule ℂ D} (dual : Bool)
    {f : Fin n → D} (hf : ∀ c, f c ∈ genSub E V)
    (h0 : ∀ y ∈ V, ∀ ξ x, cf dual ε σ ((y : D) : H) ξ (fun c => ((f c : D) : H)) x = 0) : f = 0 := by sorry
