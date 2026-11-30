-- Prove2me | Theorems.hex_c8.hex_c6.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_wa_wb
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.wa_wb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:12.128308+00:00
-- url     : https://prove2.me/theorems/c8c61c17-5d51-5d99-aa5b-17ef70c5db48
-- title:
--   Chart: wa wb
-- statement:
--   The Chart construction uses the wa wb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChartFactPf.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChartFactPf.lean#L63-L67

import Definitions.hex_7b.hex_a3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPPf
import Definitions.hex_7a.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.wa_wb (d : ℕ) (R : Type) [CommRing R] : wa d R ≫ wb d R =
    (prod.lift (Pj.pt (vec1 MvPolynomial.X)) (spMap MvPolynomial.C) :
      sp (MvPolynomial (Fin d) R) ⟶ PR (d + 1) 0 R) := by sorry
