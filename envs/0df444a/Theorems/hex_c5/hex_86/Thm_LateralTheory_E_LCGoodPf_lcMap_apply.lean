-- Prove2me | Theorems.hex_c5.hex_86.Thm_LateralTheory_E_LCGoodPf_lcMap_apply
-- name    : LateralTheory.E.LCGoodPf.lcMap_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:53:29.871303+00:00
-- url     : https://prove2.me/theorems/c5867000-ab81-5211-a37d-e15b63f079b2
-- title:
--   LCGood Pf: lc Map apply
-- statement:
--   The LCGood Pf construction uses the lc Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCGoodPf.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LCGoodPf.lean#L31-L33

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_27.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_LCGoodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory.E.t_E1Cut
open LateralTheory LateralTheory.E LateralTheory.E.LCGoodPf

theorem LateralTheory.E.LCGoodPf.lcMap_apply {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {Y : Type}
    (φ : LocallyConstant (PrimeSpectrum A) Y) (z : PrimeSpectrum B) :
    lcMap f φ z = φ (PrimeSpectrum.comap f z) := by sorry
