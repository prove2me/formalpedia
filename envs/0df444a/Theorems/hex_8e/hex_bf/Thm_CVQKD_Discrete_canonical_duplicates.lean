-- Prove2me | Theorems.hex_8e.hex_bf.Thm_CVQKD_Discrete_canonical_duplicates
-- name    : CVQKD.Discrete.canonical_duplicates
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:45:19.999849+00:00
-- url     : https://prove2.me/theorems/8ebfd735-7883-5fd2-8299-74f7ddaec31b
-- title:
--   canonical duplicates (Discrete.Radial.Endpoint)
-- statement:
--   In the `CVQKD.Discrete.Radial.Endpoint` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.canonical_duplicates`) establishes the formalized property **canonical duplicates** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 6, importing 13 definition bundles and 11 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.canonical_duplicates` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.canonical_duplicates (hn : 2 ≤ n) {K q : ℕ} {ρ : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hρ : ρ.PosSemidef) (m : Fin q) : let ψ := canonicalVector n K ρ (∀ a : Fin (K+1), duplicate n m a ψ ∈ pairCutoff n (K+q-1)) ∧ (∑ a : Fin (K+1), ‖duplicate n m a ψ‖^2) ≤ ρ.trace.re ∧ (∑ a : Fin (K+1), copyUnit n a m (physicalEveEquiv n (duplicate n m a ψ))) = physicalEveEquiv n ψ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Endpoint.lean#L38-L50

import Definitions.hex_4a.hex_9d.Def_CVQKD_Discrete_Radial_Duplicates
import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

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

theorem CVQKD.Discrete.canonical_duplicates (hn : 2 ≤ n) {K q : ℕ}
    {ρ : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hρ : ρ.PosSemidef) (m : Fin q) :
    let ψ := canonicalVector n K ρ
    (∀ a : Fin (K+1), duplicate n m a ψ ∈ pairCutoff n (K+q-1)) ∧
    (∑ a : Fin (K+1), ‖duplicate n m a ψ‖^2) ≤ ρ.trace.re ∧
    (∑ a : Fin (K+1), copyUnit n a m (physicalEveEquiv n (duplicate n m a ψ))) =
      physicalEveEquiv n ψ := by sorry
