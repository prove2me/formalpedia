-- Prove2me | Theorems.hex_86.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_trace_map_subtype
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.trace_map_subtype
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:51:21.290322+00:00
-- url     : https://prove2.me/theorems/8607110d-aea1-534a-9afa-1b496b73b74c
-- title:
--   TRGap: trace map subtype
-- statement:
--   The TRGap construction uses the trace map subtype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/SupTrace.lean#L56-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/SupTrace.lean#L56-L69

import Definitions.hex_f8.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_WKTensFockGenSub
import Definitions.hex_a9.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TotalDegreeBindLeOfLinear
import Definitions.hex_3f.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_DetOneSubEqSumMinors
import Definitions.hex_23.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteExteriorPower
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_f6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Arbitrary
import Definitions.hex_dd.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SupTrace
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.trace_map_subtype {L : Submodule ℂ D} [FiniteDimensional ℂ L] (g : D →ₗ[ℂ] D) (hg : ∀ x ∈ L, g x ∈ L)
    (f : H →ₗ[ℂ] H) (hf : ∀ x ∈ L.map D.subtype, f x ∈ L.map D.subtype) (hfg : ∀ x : D, f x = g x) :
    LinearMap.trace ℂ (L.map D.subtype) (f.restrict hf) = LinearMap.trace ℂ L (g.restrict hg) := by sorry
