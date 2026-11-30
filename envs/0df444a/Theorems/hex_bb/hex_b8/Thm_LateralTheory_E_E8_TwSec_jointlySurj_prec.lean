-- Prove2me | Theorems.hex_bb.hex_b8.Thm_LateralTheory_E_E8_TwSec_jointlySurj_prec
-- name    : LateralTheory.E.E8.TwSec.jointlySurj_prec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:53:35.871318+00:00
-- url     : https://prove2.me/theorems/bbb8af2e-427c-5a42-b3f8-0b2ef42213b3
-- title:
--   Tw Sec: jointly Surj prec
-- statement:
--   The Tw Sec construction uses the jointly Surj prec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOfRingsLocInjPf.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOfRingsLocInjPf.lean#L8-L9

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_e4.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_LeafOfRingsLocInjPf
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
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.TwSec

theorem LateralTheory.E.E8.TwSec.jointlySurj_prec (P : MorphismProperty Scheme.{0}) : Scheme.JointlySurjective (Scheme.precoverage P) := by sorry
