-- Prove2me | Theorems.hex_b6.hex_3c.Thm_CVQKD_Components_normalizedOneCopyBobVector_eveMarginal
-- name    : CVQKD.Components.normalizedOneCopyBobVector_eveMarginal
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:09.169018+00:00
-- url     : https://prove2.me/theorems/b63cb171-babb-5be2-80a2-3c29fcd0b169
-- title:
--   normalized One Copy Bob Vector eve Marginal (Components.OneCopyConditional)
-- statement:
--   In the `CVQKD.Components.OneCopyConditional` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.normalizedOneCopyBobVector_eveMarginal`) establishes the following result: The other marginal is exactly the original Bob-conditioned Eve operator.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 11 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.normalizedOneCopyBobVector_eveMarginal` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.normalizedOneCopyBobVector_eveMarginal (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) : pureEveMarginal (normalizedOneCopyBobVector Λ y) = bobConditional 1 Λ y`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyConditional.lean#L60-L66

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Bob's actual partial optical bra, its probability normalization, and both
full-space marginals. The physical Bob amplitude is conjugate(y). -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.normalizedOneCopyBobVector_eveMarginal (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    pureEveMarginal (normalizedOneCopyBobVector Λ y) = bobConditional 1 Λ y := by sorry
