-- Prove2me | Theorems.hex_8b.hex_65.Thm_LateralTheory_E_LiftPf_natHom
-- name    : LateralTheory.E.LiftPf.natHom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:03:36.511131+00:00
-- url     : https://prove2.me/theorems/8b651877-0bf1-539f-962d-3cd9db5dbd3a
-- title:
--   Lift Pf: nat Hom
-- statement:
--   The Lift Pf construction uses the nat Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LiftPf.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LiftPf.lean#L62-L66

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

theorem LateralTheory.E.LiftPf.natHom (I : Ideal B) {P Q : PartDiagCut.Part (B ⧸ I)} (h : P ≤ Q) :
    (stageMap I h).comp (βP I P) = βP I Q := by sorry
