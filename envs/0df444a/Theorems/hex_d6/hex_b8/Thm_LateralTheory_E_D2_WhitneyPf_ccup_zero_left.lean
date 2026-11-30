-- Prove2me | Theorems.hex_d6.hex_b8.Thm_LateralTheory_E_D2_WhitneyPf_ccup_zero_left
-- name    : LateralTheory.E.D2.WhitneyPf.ccup_zero_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:12.558903+00:00
-- url     : https://prove2.me/theorems/d6b873d3-821d-5ee6-9b1d-7f1ee625fe61
-- title:
--   Whitney Pf: ccup zero left
-- statement:
--   The Whitney Pf construction uses the ccup zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafWhitneyPf.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafWhitneyPf.lean#L62-L64

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_8c.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafWhitneyPf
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
open LateralTheory LateralTheory.E LateralTheory.E.D2 LateralTheory.E.D2.WhitneyPf
variable {q : ℕ}

theorem LateralTheory.E.D2.WhitneyPf.ccup_zero_left {E : Spc} {i j k : ℕ} (b : Ht q E (2 * j) j) (hk : i + j = k) :
    ccup (0 : Ht q E (2 * i) i) b hk = 0 := by sorry
