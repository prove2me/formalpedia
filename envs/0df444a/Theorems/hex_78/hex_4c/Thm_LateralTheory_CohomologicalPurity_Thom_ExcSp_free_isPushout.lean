-- Prove2me | Theorems.hex_78.hex_4c.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_free_isPushout
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.free_isPushout
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:16.142465+00:00
-- url     : https://prove2.me/theorems/784c97f7-6923-5615-b405-e094aede7328
-- title:
--   Exc Sp: free is Pushout
-- statement:
--   The Exc Sp construction uses the free is Pushout property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDblCokPf.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDblCokPf.lean#L25-L32

import Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
import Definitions.hex_16.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDblCokPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.free_isPushout (R : Type) [CommRing R] (P : Arrow Spc) (p : ℕ) :
    IsPushout ((free R).map (P.hom.app (op (SimplexCategory.mk p))))
      ((free R).map (P.hom.app (op (SimplexCategory.mk p))))
      ((free R).map ((dbl.inl P).app (op (SimplexCategory.mk p))))
      ((free R).map ((dbl.inr P).app (op (SimplexCategory.mk p)))) := by sorry
