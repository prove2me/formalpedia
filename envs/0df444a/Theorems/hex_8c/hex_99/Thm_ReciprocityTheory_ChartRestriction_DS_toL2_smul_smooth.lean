-- Prove2me | Theorems.hex_8c.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_toL2_smul_smooth
-- name    : ReciprocityTheory.ChartRestriction.DS.toL2_smul_smooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T14:29:19.386318+00:00
-- url     : https://prove2.me/theorems/8c9986f1-70e8-595d-8a23-c20ae65d6085
-- title:
--   DS: to L2 smul smooth
-- statement:
--   The DS construction uses the to L2 smul smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SquareIntegrableInnerProduct.lean#L118-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SquareIntegrableInnerProduct.lean#L118-L141

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_31.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SquareIntegrableInnerProduct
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
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.toL2_smul_smooth (ε : Fin n → Bool) (c : ℂ) (F : Matrix (Fin n) (Fin n) ℂ → ℂ) :
    toL2 ε (c • F) = c • toL2 ε F := by sorry
