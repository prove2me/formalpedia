-- Prove2me | Theorems.hex_c5.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_layer_kStable
-- name    : ReciprocityTheory.ChartRestriction.DS.layer_kStable
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T00:36:57.106334+00:00
-- url     : https://prove2.me/theorems/c5858db1-054c-4e03-8399-cc86de8db651
-- title:
--   DS: layer k Stable
-- statement:
--   The DS construction uses the layer k Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/BochnerInequality/LayerBasic.lean#L49-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/BochnerInequality/LayerBasic.lean#L49-L78

import Definitions.hex_3b.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasValK
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_78.hex_3b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerBasic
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}

theorem ReciprocityTheory.ChartRestriction.DS.layer_kStable (hE : IsGlRep E) (hV : IsKStableSub ε E V) (k : ℕ) :
    IsKStableSub ε E (layer ε E V k) := by sorry
