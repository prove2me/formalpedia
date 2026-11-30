-- Prove2me | Theorems.hex_bb.hex_f0.Thm_LateralTheory_E_LeafBaseChangeFieldPf_ratMap_algebraMap
-- name    : LateralTheory.E.LeafBaseChangeFieldPf.ratMap_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:07.243508+00:00
-- url     : https://prove2.me/theorems/bbf00091-fdbc-5554-8d73-7f74ac32af30
-- title:
--   Leaf Base Change Field Pf: rat Map algebra Map
-- statement:
--   The Leaf Base Change Field Pf construction uses the rat Map algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBaseChangeFieldPf.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBaseChangeFieldPf.lean#L22-L27

import Definitions.hex_55.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveVCut
import Definitions.hex_bf.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafBaseChangeFieldPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField
open LateralTheory LateralTheory.E LateralTheory.E.LeafBaseChangeFieldPf

theorem LateralTheory.E.LeafBaseChangeFieldPf.ratMap_algebraMap (F G : Type) [Field F] [Field G] [Algebra F G] (f : F) :
    ratMap F G (algebraMap F (RatFunc F) f) = algebraMap G (RatFunc G) (algebraMap F G f) := by sorry
