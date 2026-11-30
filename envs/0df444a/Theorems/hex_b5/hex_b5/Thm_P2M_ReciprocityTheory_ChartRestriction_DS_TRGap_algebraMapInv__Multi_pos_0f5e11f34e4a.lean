-- Prove2me | Theorems.hex_b5.hex_b5.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_algebraMapInv__Multi_pos_0f5e11f34e4a
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_algebraMapInv__Multi_pos_0f5e11f34e4a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:09:03.940212+00:00
-- url     : https://prove2.me/theorems/b5b548db-bdcd-560b-bfd1-32618270d326
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS TRGap algebra Map Inv  Multi pos 0f5e11f34e4a: P2 M Reciprocity Theory Chart Restriction DS TRGap algebra Map Inv  Multi pos 0f5e11f34e4a
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS TRGap algebra Map Inv  Multi pos 0f5e11f34e4a construction uses the P2 M Reciprocity Theory Chart Restriction DS TRGap algebra Map Inv  Multi pos 0f5e11f34e4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AlgebraMapInvFf.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AlgebraMapInvFf.lean#L74-L80

import Definitions.hex_cd.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysDiagSingle
import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_algebraMapInv__Multi_pos_0f5e11f34e4a (p : ℕ) (v : Fin p → (Fin n × Fin n → ℂ)) (hp : 0 < p) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ιMulti ℂ p v) = 0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«TRGap».«algebraMapInv_ιMulti_pos» := P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_algebraMapInv__Multi_pos_0f5e11f34e4a
