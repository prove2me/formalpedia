-- Prove2me | Theorems.hex_5f.hex_78.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuMapPf_nuR_pow
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.nuR_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:33:03.761108+00:00
-- url     : https://prove2.me/theorems/5f788f21-8c81-4875-a27c-be6725b74a39
-- title:
--   Leaf Kum Mu Map Pf: nu R pow
-- statement:
--   The Leaf Kum Mu Map Pf construction uses the nu R pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuMapPf.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuMapPf.lean#L123-L125

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf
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
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuMapPf
variable (q : ℕ) [NeZero q]

theorem LateralTheory.E.H2CurveOrder.LeafKumMuMapPf.nuR_pow : nuR q ≫ LateralTheory.E.H2CurveOrder.LeafKumSeqPf.powNat q = 0 := by sorry
