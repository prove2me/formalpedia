-- Prove2me | Theorems.hex_4d.hex_db.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPowPf_isUnit_of_basicOpen_top
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf.isUnit_of_basicOpen_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:39.022578+00:00
-- url     : https://prove2.me/theorems/4ddb33bd-b061-4549-ada5-35f9b0bbe87b
-- title:
--   Leaf Kum Mu Surj Pow Pf: is Unit of basic Open top
-- statement:
--   The Leaf Kum Mu Surj Pow Pf construction uses the is Unit of basic Open top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPowPf.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPowPf.lean#L40-L44

import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Definitions.hex_83.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPowPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf

theorem LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf.isUnit_of_basicOpen_top {V : Scheme.{0}} (t : Γ(V, ⊤)) (h : V.basicOpen t = ⊤) : IsUnit t := by sorry
