-- Prove2me | Theorems.hex_4c.hex_33.Thm_QEC_Coding_HighDimensionalExpander_FiniteGeometry_natCard_rankOneSubspaces_finFour
-- name    : QEC.Coding.HighDimensionalExpander.FiniteGeometry.natCard_rankOneSubspaces_finFour
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T10:50:30.78627+00:00
-- url     : https://prove2.me/theorems/4c33aace-ef03-4151-8188-b1101667ae08
-- title:
--   Finite Geometry: nat Card rank One Subspaces fin Four
-- statement:
--   The Finite Geometry construction uses the nat Card rank One Subspaces fin Four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/Combinatorics/FiniteGrassmannian.lean#L238-L252
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/Combinatorics/FiniteGrassmannian.lean#L238-L252

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Definitions.hex_84.hex_43.Def_QEC_Coding_HighDimensionalExpander_Combinatorics_FiniteGrassmannian
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.FiniteGeometry
open Module

theorem QEC.Coding.HighDimensionalExpander.FiniteGeometry.natCard_rankOneSubspaces_finFour
    (k : Type*) [Field k] [Fintype k] :
    Nat.card (FiniteGrassmannian k (Fin 4 → k) 1) =
      Fintype.card k ^ 3 + Fintype.card k ^ 2 + Fintype.card k + 1 := by sorry
