-- Prove2me | Theorems.hex_63.hex_08.Thm_LateralTheory_E_LeafSHSysPf_isLocalRing_of_cof
-- name    : LateralTheory.E.LeafSHSysPf.isLocalRing_of_cof
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:03.319224+00:00
-- url     : https://prove2.me/theorems/63085d5d-bf2c-545a-a24e-94a3ca84a94b
-- title:
--   Leaf SHSys Pf: is Local Ring of cof
-- statement:
--   The Leaf SHSys Pf construction uses the is Local Ring of cof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHSysPf.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHSysPf.lean#L33-L42

import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafSHSysPf
open LateralTheory.E.E4 LateralTheory.E.LeafVanBStalkPf

theorem LateralTheory.E.LeafSHSysPf.isLocalRing_of_cof {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (c : Cocone D)
    (hc : IsColimit c) (hC : Cof D c) : IsLocalRing c.pt := by sorry
