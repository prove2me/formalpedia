-- Prove2me | Theorems.hex_bc.hex_b9.Thm_RationalMatrix_positive_definite_binary_inverse
-- name    : RationalMatrix.positive_definite_binary_inverse
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T18:26:14.129111+00:00
-- url     : https://prove2.me/theorems/bcb920f2-65d4-4ae0-a179-83018d1f8f5f
-- title:
--   Binary inversion of a positive definite rational matrix with a dimension-explicit output height
-- statement:
--   The rational matrix inverse program correctly writes the canonical inverse of any positive definite rational matrix. Its time and output volume have a uniform polynomial bound. If the coefficients have at most H magnitude bits, the inverse coefficients have O(n³(H+1)) magnitude bits with the stated explicit exponent.
-- source:
--   The rational binary matrix inversion underlying EdgeSublinearMWIS.Main.exact_binary_oracle_feasibility. Recorded for use in bounded integer feasibility and precision-sensitive iteration.

import Definitions.hex_f4.hex_9b.Def_EdgeSublinearMWIS_Main_BinaryOracleImplementation
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.InverseMath

namespace RationalMatrix

theorem positive_definite_binary_inverse :
    ∃ C e : ℕ,0 < C ∧ ∀ (n H : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (input : SignedMatrix),
      RepresentsMatrix input A → (castMatrix A).PosDef →
      (∀ i j,(A i j).num.natAbs ≤ 2^H ∧ (A i j).den ≤ 2^H) →
      matrixInverseWordsRealizer.time input ≤ C*(volume input+n+H+4)^e ∧
      volume (matrixInverseWords input) ≤ C*(volume input+n+H+4)^e ∧
      RepresentsMatrix (matrixInverseWords input) A⁻¹ ∧
      (∀ row∈matrixInverseWords input,VectorCanonical row) ∧
      ∀ i j,(A⁻¹ i j).num.natAbs ≤ 2^(n*n*H+n*n+((n*n+1)*H)*n) ∧
        (A⁻¹ i j).den ≤ 2^(n*n*H+n*n+((n*n+1)*H)*n) := by sorry

end RationalMatrix
