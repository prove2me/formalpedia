-- Prove2me | Theorems.hex_99.hex_15.Thm_LateralTheory_EtaleTrace_ps_isUnit_of_quot
-- name    : LateralTheory.EtaleTrace.ps_isUnit_of_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:45:18.178816+00:00
-- url     : https://prove2.me/theorems/9915de52-33cc-5656-ab07-183618456597
-- title:
--   Etale Trace: ps is Unit of quot
-- statement:
--   The Etale Trace construction uses the ps is Unit of quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PrimSplitPf.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PrimSplitPf.lean#L8-L12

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

theorem LateralTheory.EtaleTrace.ps_isUnit_of_quot {A : Type} [CommRing A] (x : A)
    (h : ∀ m : Ideal A, m.IsMaximal → Ideal.Quotient.mk m x ≠ 0) : IsUnit x := by sorry
