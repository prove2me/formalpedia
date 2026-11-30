-- Prove2me | Theorems.hex_b0.hex_c8.Thm_LateralTheory_E_IterCompPf_IterComp_of
-- name    : LateralTheory.E.IterCompPf.IterComp_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:03:21.340874+00:00
-- url     : https://prove2.me/theorems/b0c80be6-1379-55ec-9c82-2ae7ffe33d58
-- title:
--   Iter Comp Pf: Iter Comp of
-- statement:
--   The Iter Comp Pf construction uses the Iter Comp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IterCompPf.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IterCompPf.lean#L20-L26

import Definitions.hex_a6.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_ChowGraphCut
import Definitions.hex_9b.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_IterCompPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut
open LateralTheory LateralTheory.E LateralTheory.E.IterCompPf

theorem LateralTheory.E.IterCompPf.IterComp_of : LateralTheory.E.ChowGraphCut.IterComp := by sorry
