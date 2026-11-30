-- Prove2me | Theorems.hex_b7.hex_09.Thm_LateralTheory_E_LeafKumFieldPf_kumSeq
-- name    : LateralTheory.E.LeafKumFieldPf.kumSeq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:38:36.577459+00:00
-- url     : https://prove2.me/theorems/b7093e89-b6d7-5ac4-8d77-5daaaaf10e98
-- title:
--   Leaf Kum Field Pf: kum Seq
-- statement:
--   The Leaf Kum Field Pf construction uses the kum Seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerFields.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerFields.lean#L24-L25

import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
import Definitions.hex_b3.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_ResMapNsmulHomotopy
import Definitions.hex_e0.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuPf
import Definitions.hex_6a.hex_1f.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields_H0Naturality
import Definitions.hex_6b.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields_GmSecSurj
import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
import Definitions.hex_be.hex_e9.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields
import Theorems.hex_0b.hex_82.Thm_LateralTheory_E_H2CurveOrder_kumSeq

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafKumFieldPf
open LateralTheory.E.E4

theorem LateralTheory.E.LeafKumFieldPf.kumSeq : LateralTheory.E.LeafKumCut.LeafKumSeq := by sorry
