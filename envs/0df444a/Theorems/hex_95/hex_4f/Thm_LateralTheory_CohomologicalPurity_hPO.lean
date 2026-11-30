-- Prove2me | Theorems.hex_95.hex_4f.Thm_LateralTheory_CohomologicalPurity_hPO
-- name    : LateralTheory.CohomologicalPurity.hPO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:59.611357+00:00
-- url     : https://prove2.me/theorems/954f750c-ebb8-5f80-91cf-ee03da00a5c4
-- title:
--   Cohomological Purity: h PO
-- statement:
--   The Cohomological Purity construction uses the h PO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L112-L115

import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Definitions.hex_d8.hex_3d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcDegPf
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
variable (R : Type) [CommRing R]

theorem LateralTheory.CohomologicalPurity.hPO (P : Arrow Spc) (p : SimplexCategoryᵒᵖ) :
    IsPushout ((free R).map (P.hom.app p)) ((free R).map (P.hom.app p)) ((free R).map ((dbl.inl P).app p))
      ((free R).map ((dbl.inr P).app p)) := by sorry
