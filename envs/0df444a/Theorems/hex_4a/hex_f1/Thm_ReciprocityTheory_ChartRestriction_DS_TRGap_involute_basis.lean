-- Prove2me | Theorems.hex_4a.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_involute_basis
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.involute_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:18.714136+00:00
-- url     : https://prove2.me/theorems/4af1ece4-67e2-544f-9817-7abf3f3639c2
-- title:
--   TRGap: involute basis
-- statement:
--   The TRGap construction uses the involute basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteFfMapsTo.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteFfMapsTo.lean#L89-L91

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Definitions.hex_44.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteFfMapsTo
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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.involute_basis (S : Finset (Fin (n * n))) :
    CliffordAlgebra.involute (fockBasis n S) = ((-1 : ℂ) ^ S.card) • fockBasis n S := by sorry
