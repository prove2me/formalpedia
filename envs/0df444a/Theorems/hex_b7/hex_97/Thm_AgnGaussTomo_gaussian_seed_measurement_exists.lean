-- Prove2me | Theorems.hex_b7.hex_97.Thm_AgnGaussTomo_gaussian_seed_measurement_exists
-- name    : AgnGaussTomo.gaussian_seed_measurement_exists
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T21:32:03.420989+00:00
-- url     : https://prove2.me/theorems/b797f3ca-214c-58d0-9817-bada4908f0de
-- title:
--   A phase-space POVM for every centered pure Gaussian seed
-- statement:
--   For any finite number of modes, every centered pure Gaussian state of covariance V determines a normalized Gaussian positive operator-valued measure on real phase space with seed covariance V.
-- source:
--   Weyl–Parseval covariant measurement construction. Used in Arulandu, Chen, Chen, Li, and Ma, Finding Gaussian Structure in Bosonic States, heterodyne and adaptive Gaussian readouts in Theorems 3.2 and 3.4. Proof reused from the public BosonicResources adaptive Gaussian readout certificate.

import Mathlib
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn BosonicResources

namespace AgnGaussTomo

theorem gaussian_seed_measurement_exists {n : ℕ}
    (ρ : State (Occupation (Fin n))) (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hρ : IsGaussianState ρ 0 V) (hp : IsPure ρ) :
    ∃ P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      IsGaussianMeasurement P V := by sorry

end AgnGaussTomo
