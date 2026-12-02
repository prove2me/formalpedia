-- Prove2me | Theorems.hex_7b.hex_d0.Thm_LateralTheory_EtaleTrace_splitLoc
-- name    : LateralTheory.EtaleTrace.splitLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:43:47.496093+00:00
-- url     : https://prove2.me/theorems/7bd0b556-e038-52f8-b9bd-722ef250266b
-- title:
--   Etale Trace: split Loc
-- statement:
--   The Etale Trace construction uses the split Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPfSplit.lean#L22-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPfSplit.lean#L22-L44

import Definitions.hex_ae.hex_da.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPf
import Definitions.hex_20.hex_00.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.splitLoc : SplitLoc := by sorry
