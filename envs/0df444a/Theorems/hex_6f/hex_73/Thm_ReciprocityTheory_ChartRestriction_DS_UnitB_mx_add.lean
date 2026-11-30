-- Prove2me | Theorems.hex_6f.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_mx_add
-- name    : ReciprocityTheory.ChartRestriction.DS.UnitB.mx_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:28:19.774836+00:00
-- url     : https://prove2.me/theorems/6f7389b9-cdc6-5b32-88f6-ae7e50945d35
-- title:
--   Unit B: mx add
-- statement:
--   The Unit B construction uses the mx add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L45-L46

import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_f7.hex_5b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitB
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] (T : Fin n → Fin n → Module.End ℂ W)

theorem ReciprocityTheory.ChartRestriction.DS.UnitB.mx_add (X X' : Matrix (Fin n) (Fin n) ℂ) : mx T (X + X') = mx T X + mx T X' := by sorry
