-- Prove2me | Theorems.hex_a3.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_fdph_preimage
-- name    : ReciprocityTheory.ChartRestriction.DS.fdph_preimage
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:23:37.871222+00:00
-- url     : https://prove2.me/theorems/a3fbe8d4-84ae-5670-ad83-0c560df6821c
-- title:
--   DS: fdph preimage
-- statement:
--   The DS construction uses the fdph preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarHaarA.lean#L97-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarHaarA.lean#L97-L109

import Definitions.hex_31.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarBasic
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_f6.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaarA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.fdph_preimage (ε : Fin n → Bool) (S : Set (UJ ε)) :
    Set.preimage (β := Fin n → Fin n → ℂ) polarM (Set.image (β := Fin n → Fin n → ℂ) (fun g : UJ ε => toM g) S) =
      fdphPhi ε ⁻¹' S := by sorry
