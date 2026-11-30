-- Prove2me | Theorems.hex_61.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_continuous_exp_neg_potential_conj
-- name    : ReciprocityTheory.ChartRestriction.DS.continuous_exp_neg_potential_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:29:57.148581+00:00
-- url     : https://prove2.me/theorems/614cad9e-a3c2-4d79-b856-aa12933a23de
-- title:
--   DS: continuous exp neg potential conj
-- statement:
--   The DS construction uses the continuous exp neg potential conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/IntegrableOfContinuousCompact.lean#L126-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/IntegrableOfContinuousCompact.lean#L126-L128

import Definitions.hex_da.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumInnerBasisSqEqAdjoint
import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
import Definitions.hex_bf.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_EigenvectorUnitaryMulStar
import Definitions.hex_70.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PBridge
import Definitions.hex_31.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarBasic
import Definitions.hex_bd.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPPos
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_0f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntegrableOfContinuousCompact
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.continuous_exp_neg_potential_conj {ε : Fin n → Bool} (lam : Fin n → ℝ) (z : PCoord ε → ℂ) :
    Continuous (fun k : KG ε => Real.exp (-Ph lam (toMK k⁻¹ * pmat z * toMK k))) := by sorry
