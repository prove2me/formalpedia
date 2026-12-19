-- Prove2me | Theorems.hex_a4.hex_3a.Thm_CVQKD_Discrete_canonical_branch
-- name    : CVQKD.Discrete.canonical_branch
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:30.030274+00:00
-- url     : https://prove2.me/theorems/a43adb07-9ffb-5091-912e-cb12b8f2f45f
-- title:
--   canonical branch (Discrete.Recovery.Instrument)
-- statement:
--   In the `CVQKD.Discrete.Recovery.Instrument` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.canonical_branch`) establishes the following result: The state in each rotated recovery branch of the canonical input is exactly its ensemble weight times the unrotated input's measured Eve state. This equality is pointwise and precedes any acceptance test.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 11 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.canonical_branch` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.canonical_branch (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive) (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1) (j : Flag n K) (x : Space (ABModes n)) : branchState (recoveryChannel n K ρ e₀) j (eveBra (abAction n ((fixedEnsemble n K).unitary j) x) (canonicalInput n K ρ)) = ((fixedEnsemble n K).weight j : ℂ) • crossMap (eveBra x) (eveBra x) ρ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Instrument.lean#L109-L140

import Definitions.hex_f9.hex_9a.Def_CVQKD_Discrete_Recovery_BranchForm
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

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
variable {n K : ℕ}
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

theorem CVQKD.Discrete.canonical_branch (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (j : Flag n K) (x : Space (ABModes n)) :
    branchState (recoveryChannel n K ρ e₀) j
      (eveBra (abAction n ((fixedEnsemble n K).unitary j) x) (canonicalInput n K ρ)) =
      ((fixedEnsemble n K).weight j : ℂ) • crossMap (eveBra x) (eveBra x) ρ := by sorry
