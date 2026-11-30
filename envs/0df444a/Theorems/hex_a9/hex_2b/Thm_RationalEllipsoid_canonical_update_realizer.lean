-- Prove2me | Theorems.hex_a9.hex_2b.Thm_RationalEllipsoid_canonical_update_realizer
-- name    : RationalEllipsoid.canonical_update_realizer
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:27:42.275501+00:00
-- url     : https://prove2.me/theorems/a92bd34d-0a70-48b1-bcb9-0577700d95c1
-- title:
--   A polynomial-time bit realizer for a canonical rational ellipsoid update
-- statement:
--   The finite arithmetic realizer for a rounded central-cut ellipsoid update runs in polynomial time and has polynomial output size. For every represented rational shape, center, and cut of positive quadratic norm in dimension at least two, it returns canonical signed rational words representing exactly the next center and next shape, with the dyadic grid specified by the step index.
-- source:
--   The canonical-update subproof in EdgeSublinearMWIS.Main.exact_binary_oracle_feasibility, extracted for reuse in HMBinPacking Lemma 6 (Prove2Me submission f20ca005-4869-4fcf-81ca-da2479840de2, Apache-2.0).

import Mathlib
import Definitions.hex_f4.hex_9b.Def_EdgeSublinearMWIS_Main_BinaryOracleImplementation

open Matrix EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds

namespace RationalEllipsoid

theorem canonical_update_realizer :
    PolyBound canonicalEllipsoidUpdateRealizer ∧
    ∀ {n : ℕ}, 2 ≤ n → ∀ (k : ℕ)
      (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ), RepresentsMatrix bs A →
      ∀ (vs cs : SignedVector) (a c : Fin n → ℚ), RepresentsVector vs (rationalVector a) →
      RepresentsVector cs (rationalVector c) → 0 < a ⬝ᵥ (A *ᵥ a) →
      RepresentsMatrix (canonicalEllipsoidUpdate ((n,k),(bs,(vs,cs)))).1
        (GLS.EllipsoidCenter.roundedStepShape n A a
          (GLS.EllipsoidPrecision.gridDenominator (2*k+2) (2*n+4) n) (GLS.EllipsoidIteration.stepAccuracy n)) ∧
      RepresentsVector (canonicalEllipsoidUpdate ((n,k),(bs,(vs,cs)))).2
        (rationalVector (GLS.EllipsoidCenter.roundedCenter n A a c
          (GLS.EllipsoidPrecision.gridDenominator (2*k+2) (2*n+4) n))) ∧
      (∀ row ∈ (canonicalEllipsoidUpdate ((n,k),(bs,(vs,cs)))).1, VectorCanonical row) ∧
      VectorCanonical (canonicalEllipsoidUpdate ((n,k),(bs,(vs,cs)))).2 := by sorry

end RationalEllipsoid
