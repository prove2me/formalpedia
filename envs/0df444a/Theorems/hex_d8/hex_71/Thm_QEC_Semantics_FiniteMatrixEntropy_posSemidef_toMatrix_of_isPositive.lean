-- Prove2me | Theorems.hex_d8.hex_71.Thm_QEC_Semantics_FiniteMatrixEntropy_posSemidef_toMatrix_of_isPositive
-- name    : QEC.Semantics.FiniteMatrixEntropy.posSemidef_toMatrix_of_isPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:46:39.346814+00:00
-- url     : https://prove2.me/theorems/d871c44d-ebe4-484c-8d11-cc8ed00c289c
-- title:
--   Finite Matrix Entropy: pos Semidef to Matrix of is Positive
-- statement:
--   The joint matrix of a positive operator is positive semidefinite in any orthonormal basis.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/Entropy/Subadditivity.lean#L44-L49
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/Entropy/Subadditivity.lean#L44-L49

import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_fc.hex_b2.Def_QEC_Semantics_Entropy_QuditBounds
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Definitions.hex_f6.hex_bf.Def_QEC_Semantics_Entropy_Subadditivity
set_option autoImplicit false
universe u v w
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder Kronecker TensorProduct
noncomputable section
open QEC.Semantics.FiniteMatrixEntropy

theorem QEC.Semantics.FiniteMatrixEntropy.posSemidef_toMatrix_of_isPositive
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteQuantumSystem H] {n : Type v} [Fintype n] [DecidableEq n]
    (b : OrthonormalBasis n Complex H) (A : Operator H) (hA : A.IsPositive) :
    (A.toMatrix b.toBasis b.toBasis).PosSemidef := by sorry
