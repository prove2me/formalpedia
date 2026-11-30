-- Prove2me | Theorems.hex_d5.hex_35.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_lie_rsmul
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.lie_rsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:25:41.341398+00:00
-- url     : https://prove2.me/theorems/d5352da0-eebb-53b8-bfe8-5c1d2755dadc
-- title:
--   Inv CC: lie rsmul
-- statement:
--   The Inv CC construction uses the lie rsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L16-L21

import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.lie_rsmul (t : ℝ) {X : Mat k r} (hX : inLie k r X) : inLie k r ((t : ℂ) • X) := by sorry
