-- Prove2me | Theorems.hex_a6.hex_34.Thm_CVQKD_Discrete_tilted_synthesis
-- name    : CVQKD.Discrete.tilted_synthesis
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:00.215077+00:00
-- url     : https://prove2.me/theorems/a6345738-b5ab-55fc-a4f4-1b776c40e498
-- title:
--   tilted synthesis (Discrete.Synthesis.Tilt)
-- statement:
--   In the `CVQKD.Discrete.Synthesis.Tilt` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.tilted_synthesis`) establishes the formalized property **tilted synthesis** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 9 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.tilted_synthesis` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.tilted_synthesis (hn : 0 < n) {s h a : ℝ} (hs : 0 ≤ s) (ha : a^2 ≤ h) (x : Fin K × Fin q → Joint n (CanonicalCopy n)) : twoModeForm s h a (∑ i, copyUnit n i.1 i.2 (x i)) ≤ q * ∑ i, twoModeForm s h a (x i)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Synthesis/Tilt.lean#L22-L42

import Definitions.hex_4a.hex_9d.Def_CVQKD_Discrete_Radial_Duplicates
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_c8.hex_a2.Def_CVQKD_Discrete_Synthesis_Integrate
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {K q : ℕ}

theorem CVQKD.Discrete.tilted_synthesis (hn : 0 < n) {s h a : ℝ} (hs : 0 ≤ s) (ha : a^2 ≤ h)
    (x : Fin K × Fin q → Joint n (CanonicalCopy n)) :
    twoModeForm s h a (∑ i, copyUnit n i.1 i.2 (x i)) ≤
      q * ∑ i, twoModeForm s h a (x i) := by sorry
