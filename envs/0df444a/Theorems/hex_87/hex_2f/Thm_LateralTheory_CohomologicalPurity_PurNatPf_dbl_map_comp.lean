-- Prove2me | Theorems.hex_87.hex_2f.Thm_LateralTheory_CohomologicalPurity_PurNatPf_dbl_map_comp
-- name    : LateralTheory.CohomologicalPurity.PurNatPf.dbl_map_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:40:36.770134+00:00
-- url     : https://prove2.me/theorems/872fa89a-7774-5b1f-b4a3-775b456a31fe
-- title:
--   Pur Nat Pf: dbl map comp
-- statement:
--   The Pur Nat Pf construction uses the dbl map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurNatPf.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurNatPf.lean#L36-L42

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
open LateralTheory.CohomologicalPurity.PurNatPf
open PurPf

theorem LateralTheory.CohomologicalPurity.PurNatPf.dbl_map_comp {P'' P' P : Arrow Spc} (α : P'' ⟶ P') (β : P' ⟶ P) :
    dbl.map α ≫ dbl.map β = dbl.map (α ≫ β) := by sorry
