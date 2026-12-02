-- Prove2me | Theorems.hex_8d.hex_93.Thm_LateralTheory_EtaleTrace_ps_aeval_eq
-- name    : LateralTheory.EtaleTrace.ps_aeval_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:45:18.46739+00:00
-- url     : https://prove2.me/theorems/8d93beab-0d1e-5fa8-a2b6-01f63f3f5ab6
-- title:
--   Etale Trace: ps aeval eq
-- statement:
--   The Etale Trace construction uses the ps aeval eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PrimSplitPf.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PrimSplitPf.lean#L74-L78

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

theorem LateralTheory.EtaleTrace.ps_aeval_eq {A : Type} [CommRing A] {e x y : A} (h : e * x = e * y) (p : ℤ[X]) :
    e * aeval x p = e * aeval y p := by sorry
