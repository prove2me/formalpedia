-- Prove2me | Theorems.hex_8a.hex_9b.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_projectiveContragredient_measurePreserving
-- name    : QEC.Coding.HighDimensionalExpander.SphericalHecke.projectiveContragredient_measurePreserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T10:46:09.092989+00:00
-- url     : https://prove2.me/theorems/8a9b7db8-f54a-4e95-b124-a2b5ac1376cb
-- title:
--   Spherical Hecke: projective Contragredient measure Preserving
-- statement:
--   The Spherical Hecke construction uses the projective Contragredient measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/Hecke/CartanDecomposition.lean#L1397-L1403
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/HighDimensionalExpander/Hecke/CartanDecomposition.lean#L1397-L1403

import Definitions.hex_5e.hex_5f.Def_QEC_Coding_HighDimensionalExpander_Hecke_SphericalHecke
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Definitions.hex_c4.hex_2f.Def_QEC_Coding_HighDimensionalExpander_Hecke_CartanDecomposition
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open scoped LocalTopology MatrixGroups Pointwise Valued
open Module
universe u

theorem QEC.Coding.HighDimensionalExpander.SphericalHecke.projectiveContragredient_measurePreserving
    {k : Type u} [Field k] [Finite k] {d : ℕ} :
    MeasureTheory.MeasurePreserving projectiveContragredientHom
      (normalizedLocalHaarMeasure k d)
      (normalizedLocalHaarMeasure k d) := by sorry
