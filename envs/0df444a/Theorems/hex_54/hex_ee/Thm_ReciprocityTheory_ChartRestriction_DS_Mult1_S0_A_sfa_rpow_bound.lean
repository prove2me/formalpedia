-- Prove2me | Theorems.hex_54.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_sfa_rpow_bound
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.sfa_rpow_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:50:37.315172+00:00
-- url     : https://prove2.me/theorems/54eee5a7-774d-56c9-b3b2-361a3fb6eecb
-- title:
--   A: sfa rpow bound
-- statement:
--   The A construction uses the sfa rpow bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/SIntFinA.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/SIntFinA.lean#L33-L40

import Definitions.hex_31.hex_09.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_NIntAtZero
import Definitions.hex_66.hex_aa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_HaarUp
import Definitions.hex_11.hex_a7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_SIntFinA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.sfa_rpow_bound {x y C b : ℝ} (hx : 1 ≤ x) (hC : 0 < C) (hb : 0 ≤ b) (h : x ≤ C * y) :
    y ^ (-b) ≤ C ^ b * x ^ (-b) := by sorry
