-- Prove2me | Theorems.hex_78.hex_26.Thm_LateralTheory_CohomologicalPurity_LeafPurNat_of
-- name    : LateralTheory.CohomologicalPurity.LeafPurNat_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:28.55923+00:00
-- url     : https://prove2.me/theorems/7826e46f-780d-5737-bcd4-774316b55a82
-- title:
--   Cohomological Purity: Leaf Pur Nat of
-- statement:
--   The Cohomological Purity construction uses the Leaf Pur Nat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurNatPf.lean#L145-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurNatPf.lean#L145-L161

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_62.hex_85.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurNatPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open PurNatPf PurPf

theorem LateralTheory.CohomologicalPurity.LeafPurNat_of : EtalePurityNaturality := by sorry
