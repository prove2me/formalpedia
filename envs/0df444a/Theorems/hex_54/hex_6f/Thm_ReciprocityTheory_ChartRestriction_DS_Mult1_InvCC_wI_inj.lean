-- Prove2me | Theorems.hex_54.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_wI_inj
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.wI_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:29:26.682172+00:00
-- url     : https://prove2.me/theorems/546f66cb-57c5-43e7-8fe6-6b92c2953124
-- title:
--   Inv CC: w I inj
-- statement:
--   The Inv CC construction uses the w I inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCA.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCA.lean#L106-L109

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.wI_inj {a b : Fin (k + 1)} (h : wI k r a = wI k r b) : a = b := by sorry
