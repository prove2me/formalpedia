-- Prove2me | Theorems.hex_81.hex_86.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuPf_secMap_zero
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuPf.secMap_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:50:57.226504+00:00
-- url     : https://prove2.me/theorems/81860097-f713-5536-bb03-d5a42691f757
-- title:
--   Leaf Kum Mu Pf: sec Map zero
-- statement:
--   The Leaf Kum Mu Pf construction uses the sec Map zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuPf.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuPf.lean#L21-L21

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_e0.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuPf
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
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.H2CurveOrder.LeafKumMuPf.secMap_zero {F G : Shv R} {U : Scheme.{0}} (x : Sec F U) : Sec.map (0 : F ⟶ G) x = 0 := by sorry
