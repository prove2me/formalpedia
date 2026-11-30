-- Prove2me | Theorems.hex_55.hex_54.Thm_LateralTheory_E_LeafPairExtPf_etale_twist_action_induces_single_complex_pairing_holds
-- name    : LateralTheory.E.LeafPairExtPf.etale_twist_action_induces_single_complex_pairing_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:10:30.010135+00:00
-- url     : https://prove2.me/theorems/55543c6e-5dd3-4036-9b74-9597a4262c3d
-- title:
--   Leaf Pair Ext Pf: etale twist action induces single complex pairing holds
-- statement:
--   The Leaf Pair Ext Pf construction uses the etale twist action induces single complex pairing holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPairExtPf.lean#L55-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPairExtPf.lean#L55-L81

import Definitions.hex_30.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitPairGPf
import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Definitions.hex_ec.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairExtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafPairExtPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitPairGPf

theorem LateralTheory.E.LeafPairExtPf.etale_twist_action_induces_single_complex_pairing_holds : LeafActSgl := by sorry
