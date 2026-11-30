-- Prove2me | Theorems.hex_d4.hex_48.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_residueYMinpoly_monic
-- name    : QEC.Coding.HighDimensionalExpander.CartwrightSteger.residueYMinpoly_monic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T12:31:18.547205+00:00
-- url     : https://prove2.me/theorems/d448b122-322d-404b-845c-642e46bdcc9c
-- title:
--   Cartwright Steger: residue YMinpoly monic
-- statement:
--   The Cartwright Steger construction uses the residue YMinpoly monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Congruence/ResidueSelection.lean#L322-L324
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/CartwrightSteger/Congruence/ResidueSelection.lean#L322-L324

import Definitions.hex_89.hex_56.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Arithmetic_Arithmetic
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.IsAdjoinRoot
import Definitions.hex_9e.hex_2c.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Congruence_ResidueSelection
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open Polynomial IntermediateField
open ResidueSelection

theorem QEC.Coding.HighDimensionalExpander.CartwrightSteger.residueYMinpoly_monic (P : BasePrime) (r : Rank) (level : Nat) :
    (residueYMinpoly P r level).Monic := by sorry
