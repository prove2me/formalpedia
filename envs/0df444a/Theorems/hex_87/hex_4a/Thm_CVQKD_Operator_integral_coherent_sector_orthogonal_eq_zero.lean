-- Prove2me | Theorems.hex_87.hex_4a.Thm_CVQKD_Operator_integral_coherent_sector_orthogonal_eq_zero
-- name    : CVQKD.Operator.integral_coherent_sector_orthogonal_eq_zero
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:35.996088+00:00
-- url     : https://prove2.me/theorems/874a1f22-97a4-5f16-9533-468978812b61
-- title:
--   integral coherent sector orthogonal eq zero (Operator.Ambient)
-- statement:
--   In the `CVQKD.Operator.Ambient` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.integral_coherent_sector_orthogonal_eq_zero`) establishes the following result: General ambient orthogonality follows by a dominated limit of the actual finite coherent projections; no full weak resolution or density premise is used.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 10 definition bundles and 9 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.integral_coherent_sector_orthogonal_eq_zero` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.integral_coherent_sector_orthogonal_eq_zero (n : ℕ) (hn : 4 ≤ n) (k : ℕ) (η : ℝ) (hη : η < 1) (u v : PhysicalSpace n) (hu : u ∈ pairSector n k) (hv : v ∈ (pairSector n k)ᗮ) : (∫ A, inner ℂ u (normalizedCoherent n A) * inner ℂ (normalizedCoherent n A) v ∂truncatedMeasure n η) = 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/Ambient.lean#L59-L105

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.integral_coherent_sector_orthogonal_eq_zero (n : ℕ) (hn : 4 ≤ n)
    (k : ℕ) (η : ℝ) (hη : η < 1) (u v : PhysicalSpace n)
    (hu : u ∈ pairSector n k) (hv : v ∈ (pairSector n k)ᗮ) :
    (∫ A, inner ℂ u (normalizedCoherent n A) * inner ℂ (normalizedCoherent n A) v
      ∂truncatedMeasure n η) = 0 := by sorry
