-- Prove2me | Theorems.hex_a9.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_smc_cpart_unique
-- name    : ReciprocityTheory.ChartRestriction.DS.smc_cpart_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:10:12.323595+00:00
-- url     : https://prove2.me/theorems/a9dc0105-6884-5439-90b8-63aebd9324b2
-- title:
--   DS: smc cpart unique
-- statement:
--   The DS construction uses the smc cpart unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothCore.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothCore.lean#L30-L32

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

theorem ReciprocityTheory.ChartRestriction.DS.smc_cpart_unique {P Q : Matrix (Fin n) (Fin n) ℂ} (hP : inG ε P) (hQ : inG ε Q) :
    S7.cpart1 ε (P + Complex.I • Q) = P ∧ S7.cpart2 ε (P + Complex.I • Q) = Q := by sorry
