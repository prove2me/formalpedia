-- Prove2me | Theorems.hex_77.hex_8c.Thm_LateralTheory_E_ChowGraphCut_iterLine_isProper
-- name    : LateralTheory.E.ChowGraphCut.iterLine_isProper
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:25.85465+00:00
-- url     : https://prove2.me/theorems/778cee46-943b-4f34-841f-72fa3c7459d9
-- title:
--   Chow Graph Cut: iter Line is Proper
-- statement:
--   The Chow Graph Cut construction uses the iter Line is Proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChowGraphCut.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChowGraphCut.lean#L8-L13

import Definitions.hex_a3.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_ChowLCut
import Definitions.hex_a6.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_ChowGraphCut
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
open LateralTheory LateralTheory.E LateralTheory.E.ChowGraphCut

theorem LateralTheory.E.ChowGraphCut.iterLine_isProper {P S : Scheme.{0}} {q : P ⟶ S} (h : IterLine q) : IsProper q := by sorry
