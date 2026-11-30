-- Prove2me | Theorems.hex_75.hex_6b.Thm_ReciprocityTheory_ChartRestriction_DS_fdph_isHaar_of
-- name    : ReciprocityTheory.ChartRestriction.DS.fdph_isHaar_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:23:42.387724+00:00
-- url     : https://prove2.me/theorems/756b8760-196a-5d4e-8832-a906bf0bce47
-- title:
--   DS: fdph is Haar of
-- statement:
--   The DS construction uses the fdph is Haar of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarHaarA.lean#L120-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarHaarA.lean#L120-L140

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

theorem ReciprocityTheory.ChartRestriction.DS.fdph_isHaar_of (ε : Fin n → Bool)
    (hR : ∀ g : UJ ε, Measure.map (fun x => x * g) (muPolar ε) = muPolar ε)
    (hI : Measure.map (fun x : UJ ε => x⁻¹) (muPolar ε) = muPolar ε) : (muPolar ε).IsHaarMeasure := by sorry
