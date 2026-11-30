-- Prove2me | Theorems.hex_56.hex_ab.Thm_LateralTheory_KummerTheory_SHenCut_exists_lift
-- name    : LateralTheory.KummerTheory.SHenCut.exists_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:29:13.913417+00:00
-- url     : https://prove2.me/theorems/56ab9158-e6bc-5783-882b-62f932d23931
-- title:
--   SHen Cut: exists lift
-- statement:
--   The SHen Cut construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHenCutPf.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHenCutPf.lean#L27-L36

import Definitions.hex_03.hex_8c.Def_Development_EtaleCohomology_KummerTheory_SHenCut
import Definitions.hex_26.hex_ce.Def_Development_EtaleCohomology_KummerTheory_SHenCutPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.SHenCut

theorem LateralTheory.KummerTheory.SHenCut.exists_lift {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (c : Cocone D) (hc : IsColimit c)
    (f : Polynomial c.pt) : ∃ j, f ∈ lifts (show D.obj j →+* c.pt from (c.ι.app j).hom) := by sorry
