-- Prove2me | Theorems.hex_6f.hex_9d.Thm_P06_AffineMinimumQueryRankAndQuotientFibers
-- name    : P06_AffineMinimumQueryRankAndQuotientFibers
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T11:05:43.994774+00:00
-- url     : https://prove2.me/theorems/6f9d5cad-3fa4-5d9b-8ef4-df6b84c49a5e
-- title:
--   Affine minimum query rank and exact quotient-coordinate fibers
-- statement:
--   Let A be a finite F₂ matrix, and explicitly supply x₀ with Ax₀=b. The minimum codimension query rank among actual affine unary-pin/binary-equality residual systems contained in Ax=b equals n − rank(A) − Z(A), where Z(A) is the largest number of pairwise disjoint nonempty coordinate supports whose columns sum to zero. Translation by x₀ identifies legal affine systems with the homogeneous systems from the published model. On the affine solution set, quotienting ker(A) by each legal residual subspace and taking a basis gives a surjective tuple of exactly the residual codimension many F₂ coordinates; two solutions have the same tuple exactly when their translated difference belongs to the residual subspace. This is a quotient-coordinate map on the solution set, not a claimed query encoding on unrestricted ambient inputs or a machine-complexity bound.
-- source:
--   P06 research archive, execute-affine-rank.json; affine extension of the published homogeneous zero-sum-packing query-rank result.

import Definitions.hex_9f.hex_92.Def_P06_AffineQueryRankAffine

theorem P06_AffineMinimumQueryRankAndQuotientFibers {n m : ℕ}
    (A : Fin n → Fin m → ZMod 2) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2)
    (hx₀ : AffineRank.matrixActionLinearMap A x₀ = b) :
    AffineRank.minimumAffineResidualQueryRank A b x₀ hx₀ =
      n - Module.finrank (ZMod 2)
          (LinearMap.range (AffineRank.matrixActionLinearMap A)) -
        AffineRank.zeroSumPackingNumber A ∧
    (∀ E P, AffineRank.AffineLegalResidualSpace A b x₀ E P ↔
      AffineRank.LegalResidualSpace A E P) ∧
    (∀ E P (hlegal : AffineRank.LegalResidualSpace A E P),
      Function.Surjective
        (AffineRank.affineResidualCoordinateQuery A b x₀ hx₀ E P hlegal)) ∧
    (∀ E P (hlegal : AffineRank.LegalResidualSpace A E P)
      (x y : AffineRank.AffineMatrixSolutionSet A b),
      AffineRank.affineResidualCoordinateQuery A b x₀ hx₀ E P hlegal x =
          AffineRank.affineResidualCoordinateQuery A b x₀ hx₀ E P hlegal y ↔
        ((AffineRank.affineSolutionKernelEquiv A b x₀ hx₀ x) -
          (AffineRank.affineSolutionKernelEquiv A b x₀ hx₀ y) :
            LinearMap.ker (AffineRank.matrixActionLinearMap A)) ∈
          AffineRank.residualKernelSubmodule A E P) := by sorry
