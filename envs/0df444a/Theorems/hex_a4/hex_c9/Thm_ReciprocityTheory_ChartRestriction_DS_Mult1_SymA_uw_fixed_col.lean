-- Prove2me | Theorems.hex_a4.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_uw_fixed_col
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SymA.uw_fixed_col
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:54:44.826026+00:00
-- url     : https://prove2.me/theorems/a4c91434-cfb5-5124-96c1-4f6e4de45881
-- title:
--   Sym A: uw fixed col
-- statement:
--   The Sym A construction uses the uw fixed col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MulVecApplyOfRow.lean#L120-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MulVecApplyOfRow.lean#L120-L136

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SymA.uw_fixed_col {z : Fin (2 * r + k + 1) → ℂ}
    {h : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hh : h ∈ UWset k r z)
    (c : Fin (2 * r + k + 1)) (hc : c.val < r ∨ r + k < c.val) (p : Fin (2 * r + k + 1)) :
    h p c = if p = c then 1 else 0 := by sorry
