-- Prove2me | Theorems.hex_97.hex_4d.Thm_LateralTheory_CohomologicalPurity_TubeCut_quotC_bij
-- name    : LateralTheory.CohomologicalPurity.TubeCut.quotC_bij
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:23.807592+00:00
-- url     : https://prove2.me/theorems/974d0ee6-a122-5d1f-b38f-b46954954ce3
-- title:
--   Tube Cut: quot C bij
-- statement:
--   The Tube Cut construction uses the quot C bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdAffPfQuot.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdAffPfQuot.lean#L8-L30

import Definitions.hex_1d.hex_34.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPf
import Definitions.hex_55.hex_95.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPfQuot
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.quotC_bij (d : ℕ) (R : Type) [CommRing R] :
    Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (MvPolynomial.X : Fin d → MvPolynomial (Fin d) R)))).comp
      MvPolynomial.C) := by sorry
