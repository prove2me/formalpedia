-- Prove2me | Theorems.hex_81.hex_34.Thm_LateralTheory_E_LeafKumCut_prim_of_isAlgClosed
-- name    : LateralTheory.E.LeafKumCut.prim_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:25:30.082396+00:00
-- url     : https://prove2.me/theorems/81345f98-bef5-57c6-bc6f-86740ac01b5d
-- title:
--   Leaf Kum Cut: prim of is Alg Closed
-- statement:
--   The Leaf Kum Cut construction uses the prim of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKumCut.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKumCut.lean#L17-L23

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafKumCut

theorem LateralTheory.E.LeafKumCut.prim_of_isAlgClosed (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k] (hq : IsUnit (q : k)) :
    Nonempty (Prim q k) := by sorry
