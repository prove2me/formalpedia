-- Prove2me | Theorems.hex_c2.hex_57.Thm_LateralTheory_CohomologicalPurity_LeafPairPf_LeafPair_of
-- name    : LateralTheory.CohomologicalPurity.LeafPairPf.LeafPair_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:49:25.507194+00:00
-- url     : https://prove2.me/theorems/c2573c1c-0c7d-58a5-ad9c-f49ce0beb8f2
-- title:
--   Leaf Pair Pf: Leaf Pair of
-- statement:
--   The Leaf Pair Pf construction uses the Leaf Pair of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPairPf.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPairPf.lean#L53-L65

import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Definitions.hex_88.hex_5c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPairPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.KummerTheory.FlasquePf
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafPairPf

theorem LateralTheory.CohomologicalPurity.LeafPairPf.LeafPair_of : DictPf.LeafPair := by sorry
