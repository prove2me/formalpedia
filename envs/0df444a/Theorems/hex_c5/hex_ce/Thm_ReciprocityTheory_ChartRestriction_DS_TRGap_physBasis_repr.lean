-- Prove2me | Theorems.hex_c5.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_physBasis_repr
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.physBasis_repr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:54.688341+00:00
-- url     : https://prove2.me/theorems/c5ced5b1-c779-573e-8c0d-445c45dcef4f
-- title:
--   TRGap: phys Basis repr
-- statement:
--   The TRGap construction uses the phys Basis repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteFfMapsTo.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteFfMapsTo.lean#L72-L79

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.physBasis_repr (y : physFock ε) (S : LfIdx ε) :
    (physBasis ε).repr y S = (fockBasis n).repr y S.1 := by sorry
