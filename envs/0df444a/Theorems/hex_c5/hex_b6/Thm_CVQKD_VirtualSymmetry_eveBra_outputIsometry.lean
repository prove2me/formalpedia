-- Prove2me | Theorems.hex_c5.hex_b6.Thm_CVQKD_VirtualSymmetry_eveBra_outputIsometry
-- name    : CVQKD.VirtualSymmetry.eveBra_outputIsometry
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:25:32.037554+00:00
-- url     : https://prove2.me/theorems/c5b6dffa-c63e-5dda-8a7f-ae197880b417
-- title:
--   eve Bra output Isometry (VirtualSymmetry.MeasuredFlag)
-- statement:
--   In the `CVQKD.VirtualSymmetry.MeasuredFlag` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.VirtualSymmetry.eveBra_outputIsometry`) establishes the following result: Retained bra contraction commutes with an actual output isometry on the entire completed occupation tensor, without any cutoff.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 9 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.eveBra_outputIsometry` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.VirtualSymmetry.eveBra_outputIsometry {M : Type*} (x : Space M) (V : E →ₗᵢ[ℂ] F) : eveBra x ∘L (eveOutputIsometry V).toContinuousLinearMap = V.toContinuousLinearMap ∘L eveBra x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/VirtualSymmetry/MeasuredFlag.lean#L18-L33

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_8a.hex_51.Def_CVQKD_Purification_PhysicalFlag
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

noncomputable section
/-! The actual physical flagged attack has exactly the rotated-record
classical density field. All Eve operators and both honest records survive. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator ContinuousLinearMap
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem CVQKD.VirtualSymmetry.eveBra_outputIsometry {M : Type*} (x : Space M) (V : E →ₗᵢ[ℂ] F) :
    eveBra x ∘L (eveOutputIsometry V).toContinuousLinearMap =
      V.toContinuousLinearMap ∘L eveBra x := by sorry
