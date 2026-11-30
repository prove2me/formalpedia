-- Prove2me | Theorems.hex_cc.hex_d7.Thm_LateralTheory_E_PartDirectedPf_PartDirected_of
-- name    : LateralTheory.E.PartDirectedPf.PartDirected_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:01:43.918663+00:00
-- url     : https://prove2.me/theorems/ccd78fb1-6b0b-4082-ab91-4b1042614e94
-- title:
--   Part Directed Pf: Part Directed of
-- statement:
--   The Part Directed Pf construction uses the Part Directed of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartDirectedPf.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartDirectedPf.lean#L80-L82

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_90.hex_e1.Def_Development_EtaleCohomology_EtaleSheaves_PartDirectedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.PartDirectedPf
local notation "PT" => LateralTheory.E.PartDiagCut.Part
variable {A : Type} [CommRing A]

theorem LateralTheory.E.PartDirectedPf.PartDirected_of : LateralTheory.E.PartDiagCut.PartDirected := by sorry
