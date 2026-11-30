-- Prove2me | Theorems.hex_4b.hex_96.Thm_LateralTheory_E_SpreadingOutQuasiFinitenessBaseChange_spread_chain_base_change_to_larger_subalgebra
-- name    : LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange.spread_chain_base_change_to_larger_subalgebra
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:11:08.390551+00:00
-- url     : https://prove2.me/theorems/4b968d5c-de70-5c79-90d4-571e49887e2e
-- title:
--   Spreading Out Quasi Finiteness Base Change: spread chain base change to larger subalgebra
-- statement:
--   The Spreading Out Quasi Finiteness Base Change construction uses the spread chain base change to larger subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutQuasiFinitenessBaseChange.lean#L19-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutQuasiFinitenessBaseChange.lean#L19-L44

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_4f.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFinitenessBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange

theorem LateralTheory.E.SpreadingOutQuasiFinitenessBaseChange.spread_chain_base_change_to_larger_subalgebra : LateralTheory.E.SpreadingOutQuasiFiniteness.LeafBaseChangePreR := by sorry
