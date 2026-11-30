-- Prove2me | Theorems.hex_7e.hex_0a.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_lsvRightRegularRepresentation_apply
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.lsvRightRegularRepresentation_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T17:44:22.547425+00:00
-- url     : https://prove2.me/theorems/7e0a2791-3d43-4212-b0f2-780c23eff639
-- title:
--   Cartwright Steger: lsv Right Regular Representation apply
-- statement:
--   The Cartwright Steger construction uses the lsv Right Regular Representation apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/Spectrum/QuotientL2.lean#L564-L570
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/Spectrum/QuotientL2.lean#L564-L570

import Definitions.hex_6b.hex_13.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_SimpleTransitivity
import Definitions.hex_a4.hex_68.Def_QEC_Coding_HighDimensionalExpander_Spectrum_FiniteSpectrum
import Definitions.hex_cf.hex_cd.Def_QEC_Coding_HighDimensionalExpander_Hecke_SphericalRepresentation
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.Measure.Haar.Quotient
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.GroupTheory.FreeGroup.Basic
import Definitions.hex_9c.hex_21.Def_QEC_Coding_HighDimensionalExpander_Spectrum_QuotientL2
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open MeasureTheory Set
open scoped ENNReal SphericalHecke.LocalTopology MatrixGroups Pointwise
open QEC.Coding.HighDimensionalExpander.SphericalHecke

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.lsvRightRegularRepresentation_apply
    (P : BasePrime) (r : Rank) (level : Nat)
    (g : HeckeGroup (BaseField P) r.matrixRank)
    (f : LSVAutomorphicL2 P r level) :
    lsvRightRegularRepresentation P r level g f =
      DomMulAct.mk g⁻¹ • f := by sorry

attribute [defeq] QEC.Coding.HighDimensionalExpander.CartwrightSteger.lsvRightRegularRepresentation_apply
