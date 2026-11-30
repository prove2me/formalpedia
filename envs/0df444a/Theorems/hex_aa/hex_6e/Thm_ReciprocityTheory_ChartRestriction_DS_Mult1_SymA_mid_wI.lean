-- Prove2me | Theorems.hex_aa.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_mid_wI
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SymA.mid_wI
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:09:33.643473+00:00
-- url     : https://prove2.me/theorems/aa6ea924-760d-41d9-b4c2-aa86dcebc34f
-- title:
--   Sym A: mid w I
-- statement:
--   The Sym A construction uses the mid w I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MulVecApplyOfRow.lean#L227-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MulVecApplyOfRow.lean#L227-L229

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_fa.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MulVecApplyOfRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SymA.mid_wI (m : Fin (k + 1)) : mid k r (wI k r m) := by sorry
