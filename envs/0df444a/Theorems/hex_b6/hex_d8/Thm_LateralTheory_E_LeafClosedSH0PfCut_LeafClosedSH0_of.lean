-- Prove2me | Theorems.hex_b6.hex_d8.Thm_LateralTheory_E_LeafClosedSH0PfCut_LeafClosedSH0_of
-- name    : LateralTheory.E.LeafClosedSH0PfCut.LeafClosedSH0_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:10:30.363437+00:00
-- url     : https://prove2.me/theorems/b6d873a5-adfe-5e5b-bb44-395e36b47fb4
-- title:
--   Leaf Closed SH0 Pf Cut: Leaf Closed SH0 of
-- statement:
--   The Leaf Closed SH0 Pf Cut construction uses the Leaf Closed SH0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedSH0Of.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedSH0Of.lean#L8-L10

import Definitions.hex_5d.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_EmptySec
import Definitions.hex_92.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_DerivUnit
import Definitions.hex_9d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_HensQuot
import Definitions.hex_30.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_LeafClosedSH0Of
import Theorems.hex_7f.hex_ca.Thm_LateralTheory_E_LeafClosedSH0Pf_LeafClosedSH0_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedSH0PfCut
open LateralTheory.E.LeafClosedSH0Pf

theorem LateralTheory.E.LeafClosedSH0PfCut.LeafClosedSH0_of (hS : LeafSHSieve) : LateralTheory.E.LeafVanBPf.LeafClosedSH0 := by sorry
