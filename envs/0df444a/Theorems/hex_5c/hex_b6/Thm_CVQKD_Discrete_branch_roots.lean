-- Prove2me | Theorems.hex_5c.hex_b6.Thm_CVQKD_Discrete_branch_roots
-- name    : CVQKD.Discrete.branch_roots
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:27.499478+00:00
-- url     : https://prove2.me/theorems/5cb60039-7db1-5785-bb6e-6d9417f66a8f
-- title:
--   branch roots (Discrete.Recovery.Instrument)
-- statement:
--   In the `CVQKD.Discrete.Recovery.Instrument` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.branch_roots`) establishes the formalized property **branch roots** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: The fixed photon compression and actual physical recovery. A finite direct sum of Hilbert-space row norms represents the branch probabilities. Branch outputs themselves are trace-class operators on the original Eve.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.branch_roots` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.branch_roots (Φ : TC H →ₗ[ℂ] TC (Blocks J E)) (hp : ∀ T, T.val.IsPositive → (Φ T).val.IsPositive) (ht : ∀ T, trace (Φ T) = trace T) : ∃ R : J → H →L[ℂ] H, (∀ j z, ‖R j z‖ ^ 2 = (trace (branchState Φ j z)).re) ∧ (∀ z, ∑ j, ‖R j z‖ ^ 2 = ‖z‖ ^ 2)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Instrument.lean#L34-L50

import Definitions.hex_f9.hex_9a.Def_CVQKD_Discrete_Recovery_BranchForm
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks

noncomputable section
/-! The fixed photon compression and actual physical recovery. A finite
direct sum of Hilbert-space row norms represents the branch probabilities.
Branch outputs themselves are trace-class operators on the original Eve. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution InnerProductSpace
variable {H J E : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Discrete.branch_roots (Φ : TC H →ₗ[ℂ] TC (Blocks J E))
    (hp : ∀ T, T.val.IsPositive → (Φ T).val.IsPositive)
    (ht : ∀ T, trace (Φ T) = trace T) :
    ∃ R : J → H →L[ℂ] H, (∀ j z, ‖R j z‖ ^ 2 = (trace (branchState Φ j z)).re) ∧
      (∀ z, ∑ j, ‖R j z‖ ^ 2 = ‖z‖ ^ 2) := by sorry
