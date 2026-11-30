-- Prove2me | Theorems.hex_63.hex_28.Thm_LateralTheory_E_LeafKumFieldPf_GmSecSurj_isSheaf_P
-- name    : LateralTheory.E.LeafKumFieldPf.GmSecSurj.isSheaf_P
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:41:08.266695+00:00
-- url     : https://prove2.me/theorems/63283423-6c17-5179-969f-de4ebd12c019
-- title:
--   Gm Sec Surj: is Sheaf P
-- statement:
--   The Gm Sec Surj construction uses the is Sheaf P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerFields/GmSecSurj.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerFields/GmSecSurj.lean#L44-L48

import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Definitions.hex_6b.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields_GmSecSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.LeafKumFieldPf LateralTheory.E.LeafKumFieldPf.GmSecSurj

theorem LateralTheory.E.LeafKumFieldPf.GmSecSurj.isSheaf_P : Presieve.IsSheaf Scheme.etaleTopology.{0} P := by sorry
