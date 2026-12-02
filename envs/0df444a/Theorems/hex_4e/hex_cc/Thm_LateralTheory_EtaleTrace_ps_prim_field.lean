-- Prove2me | Theorems.hex_4e.hex_cc.Thm_LateralTheory_EtaleTrace_ps_prim_field
-- name    : LateralTheory.EtaleTrace.ps_prim_field
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:45:17.151922+00:00
-- url     : https://prove2.me/theorems/4ecc226a-fa97-5620-8b55-38bb230def55
-- title:
--   Etale Trace: ps prim field
-- statement:
--   The Etale Trace construction uses the ps prim field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PrimSplitPf.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PrimSplitPf.lean#L19-L23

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

theorem LateralTheory.EtaleTrace.ps_prim_field {q : ℕ} {K : Type} [Field K] [NeZero (q : K)] {x : K}
    (h2 : aeval x (cyclotomic q ℤ) = 0) : IsPrimitiveRoot x q := by sorry
