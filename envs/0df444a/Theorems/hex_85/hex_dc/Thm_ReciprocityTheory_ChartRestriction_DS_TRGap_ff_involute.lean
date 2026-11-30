-- Prove2me | Theorems.hex_85.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ff_involute
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.ff_involute
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:43:16.060383+00:00
-- url     : https://prove2.me/theorems/85dcf03d-0caf-501d-a4f9-b96bd6a41971
-- title:
--   TRGap: ff involute
-- statement:
--   The TRGap construction uses the ff involute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L78-L80

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.ff_involute (k : Matrix (Fin n) (Fin n) ℂ) (x : Fock n) :
    ff ε k (CliffordAlgebra.involute x) = CliffordAlgebra.involute (ff ε k x) := by sorry
