-- Prove2me | Theorems.hex_98.hex_e9.Thm_LateralTheory_CohomologicalPurity_EquivalenceOfExcision_hki
-- name    : LateralTheory.CohomologicalPurity.EquivalenceOfExcision.hki
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:43:06.192648+00:00
-- url     : https://prove2.me/theorems/98e976a6-b3a5-5a24-b7d3-26cad2fc268d
-- title:
--   Equivalence Of Excision: hki
-- statement:
--   The Equivalence Of Excision construction uses the hki property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEqvOfExcPf.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafEqvOfExcPf.lean#L49-L55

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
import Definitions.hex_61.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEqvOfExcPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC AlgebraicGeometry CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.EquivalenceOfExcision
variable (R : Type) [CommRing R]

theorem LateralTheory.CohomologicalPurity.EquivalenceOfExcision.hki (R : Type) [CommRing R] {K : Cx R} (F : Shv R) (n : ℤ) (x : HK R K F n) :
    HK.pull R (𝟙 K) F n x = x := by sorry
