-- Prove2me | Theorems.hex_c8.hex_bb.Thm_CVQKD_Components_componentVector_coeff_finiteProduct
-- name    : CVQKD.Components.componentVector_coeff_finiteProduct
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:29.786599+00:00
-- url     : https://prove2.me/theorems/c8bbc393-84fc-5bf6-bd99-343f15752e64
-- title:
--   component Vector coeff finite Product (Components.FiniteCopyCoherent)
-- statement:
--   In the `CVQKD.Components.FiniteCopyCoherent` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.componentVector_coeff_finiteProduct`) establishes the formalized property **component Vector coeff finite Product** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: The literal physical coherent vector and actual honest/Eve component have finite products of their one-copy occupation coefficients.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 8 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.componentVector_coeff_finiteProduct` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.componentVector_coeff_finiteProduct (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (d e : Occupation (ABModes n)) : componentVector n Λ d e = ∏ i : Fin n, componentVector 1 Λ (copyOccupationCopies n d i) (copyOccupationCopies n e i)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteCopyCoherent.lean#L103-L110

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_da.hex_6f.Def_CVQKD_Components_FiniteCopyCoherent
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction

noncomputable section
/-! The literal physical coherent vector and actual honest/Eve component
have finite products of their one-copy occupation coefficients. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder TensorProduct
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem CVQKD.Components.componentVector_coeff_finiteProduct (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (d e : Occupation (ABModes n)) :
    componentVector n Λ d e = ∏ i : Fin n,
      componentVector 1 Λ (copyOccupationCopies n d i) (copyOccupationCopies n e i) := by sorry
