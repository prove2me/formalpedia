-- Prove2me | Theorems.hex_a6.hex_64.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuInjPf_shfSep
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuInjPf.shfSep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:31:41.010847+00:00
-- url     : https://prove2.me/theorems/a6645941-a0ec-5b22-8c34-3d45a9a86df9
-- title:
--   Leaf Kum Mu Inj Pf: shf Sep
-- statement:
--   The Leaf Kum Mu Inj Pf construction uses the shf Sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuInjPf.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuInjPf.lean#L12-L22

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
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
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuInjPf

theorem LateralTheory.E.H2CurveOrder.LeafKumMuInjPf.shfSep : ShfSep := by sorry
