-- Prove2me | Theorems.hex_ca.hex_0e.Thm_LateralTheory_EtaleTrace_PrimSplit_of
-- name    : LateralTheory.EtaleTrace.PrimSplit_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:45:17.23216+00:00
-- url     : https://prove2.me/theorems/ca0eed94-30e3-5a57-ae97-d7a6eb09474c
-- title:
--   Etale Trace: Prim Split of
-- statement:
--   The Etale Trace construction uses the Prim Split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PrimSplitPf.lean#L146-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PrimSplitPf.lean#L146-L146

import Definitions.hex_20.hex_00.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPfSplit
import Definitions.hex_d6.hex_18.Def_Development_EtaleCohomology_EtaleTrace_PrimSplitPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.PrimSplit_of : PrimSplit := by sorry
