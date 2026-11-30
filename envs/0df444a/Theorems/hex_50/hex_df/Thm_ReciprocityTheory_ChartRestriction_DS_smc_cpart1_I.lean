-- Prove2me | Theorems.hex_50.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_smc_cpart1_I
-- name    : ReciprocityTheory.ChartRestriction.DS.smc_cpart1_I
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:01:03.779279+00:00
-- url     : https://prove2.me/theorems/50dfb148-07d1-55ba-a53d-1d0b048465cb
-- title:
--   DS: smc cpart1 I
-- statement:
--   The DS construction uses the smc cpart1 I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothCore.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothCore.lean#L40-L41

import Definitions.hex_ef.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDefs
import Definitions.hex_89.hex_a9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_VectorComplexifiedDerivativeCommutator
import Definitions.hex_3a.hex_13.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LieOperatorConjHolds
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.smc_cpart1_I (Z : Matrix (Fin n) (Fin n) ℂ) :
    S7.cpart1 ε (Complex.I • Z) = -S7.cpart2 ε Z := by sorry
