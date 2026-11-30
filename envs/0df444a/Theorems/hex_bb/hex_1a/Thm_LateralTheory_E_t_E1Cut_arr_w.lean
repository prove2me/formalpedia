-- Prove2me | Theorems.hex_bb.hex_1a.Thm_LateralTheory_E_t_E1Cut_arr_w
-- name    : LateralTheory.E.t_E1Cut.arr_w
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:48:19.676268+00:00
-- url     : https://prove2.me/theorems/bb1a5e09-a6e1-5f63-910e-a0de21ae46ec
-- title:
--   t E1 Cut: arr w
-- statement:
--   The t E1 Cut construction uses the arr w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleDegreeZeroCohomologyEquivLocallyConstantFun.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleDegreeZeroCohomologyEquivLocallyConstantFun.lean#L108-L111

import Definitions.hex_c4.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEOne
import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E1Cut

theorem LateralTheory.E.t_E1Cut.arr_w {P P' Q Q' : PSh} {f : P ⟶ P'} {g : Q ⟶ Q'} (e : Arrow.mk f ≅ Arrow.mk g) :
    ∃ (a : P ⟶ Q) (b : P' ⟶ Q'), IsIso a ∧ IsIso b ∧ disc.map f ≫ disc.map b = disc.map a ≫ disc.map g := by sorry
