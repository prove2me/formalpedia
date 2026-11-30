-- Prove2me | Theorems.hex_a8.hex_12.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_hk_pull_comp
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.hk_pull_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:16.323946+00:00
-- url     : https://prove2.me/theorems/a81288ef-209b-57b1-ae76-44a8f928cc03
-- title:
--   Exc Sp: hk pull comp
-- statement:
--   The Exc Sp construction uses the hk pull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsRelPf.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsRelPf.lean#L8-L12

import Definitions.hex_67.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfMono
import Definitions.hex_98.hex_1a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.hk_pull_comp (R : Type) [CommRing R] {K L M : Cx R} (f : K ⟶ L) (g : L ⟶ M) (F : Shv R) (n : ℤ)
    (x : HK R M F n) : HK.pull R (f ≫ g) F n x = HK.pull R f F n (HK.pull R g F n x) := by sorry
