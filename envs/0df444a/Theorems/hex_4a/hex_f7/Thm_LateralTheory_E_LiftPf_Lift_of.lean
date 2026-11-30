-- Prove2me | Theorems.hex_4a.hex_f7.Thm_LateralTheory_E_LiftPf_Lift_of
-- name    : LateralTheory.E.LiftPf.Lift_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:03:35.865322+00:00
-- url     : https://prove2.me/theorems/4af7eb21-a993-5ecf-8ed8-63453c7bf46f
-- title:
--   Lift Pf: Lift of
-- statement:
--   The Lift Pf construction uses the Lift of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LiftPf.lean#L86-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LiftPf.lean#L86-L108

import Definitions.hex_5b.hex_25.Def_Development_EtaleCohomology_EtaleSheaves_PartCPf
import Definitions.hex_ae.hex_eb.Def_Development_EtaleCohomology_EtaleSheaves_LiftPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial LateralTheory.E.PartDiagCut
open LateralTheory LateralTheory.E LateralTheory.E.LiftPf
variable {B : Type} [CommRing B]

theorem LateralTheory.E.LiftPf.Lift_of : LateralTheory.E.PartCPf.Lift := by sorry
