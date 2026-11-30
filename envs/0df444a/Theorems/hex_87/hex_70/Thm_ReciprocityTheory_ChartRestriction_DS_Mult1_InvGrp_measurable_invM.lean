-- Prove2me | Theorems.hex_87.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_measurable_invM
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.measurable_invM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:05:00.079403+00:00
-- url     : https://prove2.me/theorems/8770cf99-07b4-5a39-9a76-14288e894dd4
-- title:
--   Inv Grp: measurable inv M
-- statement:
--   The Inv Grp construction uses the measurable inv M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroupA.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroupA.lean#L45-L55

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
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
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.measurable_invM : Measurable (invM : Mt k r → Mt k r) := by sorry
