-- Prove2me | Theorems.hex_be.hex_66.Thm_P2M_GroundTheory_Global_Elliptic_mk__eq_mk__iff_ef5a92eae359
-- name    : P2M_GroundTheory_Global_Elliptic_mk__eq_mk__iff_ef5a92eae359
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:38.896513+00:00
-- url     : https://prove2.me/theorems/be66ece3-c15b-54c6-a1b1-393675017442
-- title:
--   P2 M Ground Theory Global Elliptic mk  eq mk  iff ef5a92eae359: P2 M Ground Theory Global Elliptic mk  eq mk  iff ef5a92eae359
-- statement:
--   The P2 M Ground Theory Global Elliptic mk  eq mk  iff ef5a92eae359 construction uses the P2 M Ground Theory Global Elliptic mk  eq mk  iff ef5a92eae359 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L29-L33

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic

theorem P2M_GroundTheory_Global_Elliptic_mk__eq_mk__iff_ef5a92eae359 (a b : meroSubalgebra) :
    Ideal.Quotient.mkₐ ℂ meroNull a = Ideal.Quotient.mkₐ ℂ meroNull b ↔
      (a : ℂ → ℂ) =ᶠ[codiscrete ℂ] b := by sorry

alias «GroundTheory».«Global».«Elliptic».«mkₐ_eq_mkₐ_iff» := P2M_GroundTheory_Global_Elliptic_mk__eq_mk__iff_ef5a92eae359
