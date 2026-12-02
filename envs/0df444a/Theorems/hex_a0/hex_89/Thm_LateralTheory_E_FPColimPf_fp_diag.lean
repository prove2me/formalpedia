-- Prove2me | Theorems.hex_a0.hex_89.Thm_LateralTheory_E_FPColimPf_fp_diag
-- name    : LateralTheory.E.FPColimPf.fp_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:47:31.076781+00:00
-- url     : https://prove2.me/theorems/a089eb3a-917b-5f69-8fea-5a923c2805f9
-- title:
--   FPColim Pf: fp diag
-- statement:
--   The FPColim Pf construction uses the fp diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FPColimPf.lean#L203-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FPColimPf.lean#L203-L204

import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CompPf
import Definitions.hex_9a.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_FPColimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MvPolynomial
open LateralTheory LateralTheory.E LateralTheory.E.FPColimPf
attribute [local instance] Classical.propDecidable
variable (X : CommRingCat.{0}) (A : Type) [CommRing A] [Algebra X A]
variable {X}

theorem LateralTheory.E.FPColimPf.fp_diag (i : Idx X A) : FP X ((diag (X := X) A).obj i) := by sorry
