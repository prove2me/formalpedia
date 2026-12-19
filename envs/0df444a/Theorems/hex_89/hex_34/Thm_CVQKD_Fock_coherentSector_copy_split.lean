-- Prove2me | Theorems.hex_89.hex_34.Thm_CVQKD_Fock_coherentSector_copy_split
-- name    : CVQKD.Fock.coherentSector_copy_split
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:38.131176+00:00
-- url     : https://prove2.me/theorems/89348a74-0ae8-5ddd-bd14-97391d15b7cf
-- title:
--   coherent Sector copy split (Fock.CopyTensor)
-- statement:
--   In the `CVQKD.Fock.CopyTensor` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Fock.coherentSector_copy_split`) establishes the following result: Exact finite convolution after the explicit physical-mode regrouping.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Fock.coherentSector_copy_split` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Fock.coherentSector_copy_split (n m k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : modeRename (splitModes n m) (coherentSector (n + m) k A) = ∑ j ∈ Finset.range (k + 1), modeUnionTensorIsometry (coherentSector n j A ⊗ₜ[ℂ] coherentSector m (k - j) A)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/CopyTensor.lean#L108-L119

import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor

noncomputable section
open scoped BigOperators ComplexConjugate TensorProduct
open MvPolynomial Matrix
open CVQKD
open CVQKD.Fock
variable {M N : Type*}
variable [DecidableEq M] [DecidableEq N]

theorem CVQKD.Fock.coherentSector_copy_split (n m k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    modeRename (splitModes n m) (coherentSector (n + m) k A) =
      ∑ j ∈ Finset.range (k + 1),
        modeUnionTensorIsometry (coherentSector n j A ⊗ₜ[ℂ] coherentSector m (k - j) A) := by sorry
