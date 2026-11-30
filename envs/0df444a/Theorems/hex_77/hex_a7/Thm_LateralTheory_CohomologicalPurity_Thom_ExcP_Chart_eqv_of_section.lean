-- Prove2me | Theorems.hex_77.hex_a7.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_eqv_of_section
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.eqv_of_section
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:58:56.12475+00:00
-- url     : https://prove2.me/theorems/77a7b7bd-25b0-4a4c-b823-def65e920b32
-- title:
--   Chart: eqv of section
-- statement:
--   The Chart construction uses the eqv of section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWEqvRPf.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWEqvRPf.lean#L21-L27

import Definitions.hex_7a.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartFactPf
import Definitions.hex_1a.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvRPf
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

theorem LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.eqv_of_section {R : Type} [CommRing R] {E E' : Spc} {f : E ⟶ E'} {r : E' ⟶ E} {F : Shv R}
    (h : f ≫ r = 𝟙 _) (hr : Eqv R r F) : Eqv R f F := by sorry
