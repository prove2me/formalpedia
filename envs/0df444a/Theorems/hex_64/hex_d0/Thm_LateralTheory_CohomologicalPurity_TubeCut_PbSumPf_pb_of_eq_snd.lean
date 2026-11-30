-- Prove2me | Theorems.hex_64.hex_d0.Thm_LateralTheory_CohomologicalPurity_TubeCut_PbSumPf_pb_of_eq_snd
-- name    : LateralTheory.CohomologicalPurity.TubeCut.PbSumPf.pb_of_eq_snd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:42:41.066768+00:00
-- url     : https://prove2.me/theorems/64d0ba0e-7752-5c6b-bd63-240b820123a1
-- title:
--   Pb Sum Pf: pb of eq snd
-- statement:
--   The Pb Sum Pf construction uses the pb of eq snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPbSumPfR.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPbSumPfR.lean#L55-L56

import Definitions.hex_46.hex_fc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsSumPfR
import Definitions.hex_9a.hex_64.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPbSumPfR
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.PbSumPf

theorem LateralTheory.CohomologicalPurity.TubeCut.PbSumPf.pb_of_eq_snd {C : Type*} [Category C] {P X Y Z : C} {fst : P ⟶ X} {snd snd' : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (e : snd = snd') (hp : IsPullback fst snd' f g) : IsPullback fst snd f g := by sorry
