-- Prove2me | Theorems.hex_53.hex_5e.Thm_CVQKD_Discrete_closed_recovered_two_mode
-- name    : CVQKD.Discrete.closed_recovered_two_mode
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:02.76442+00:00
-- url     : https://prove2.me/theorems/535e0aa4-c81c-5763-b1b4-679011029b59
-- title:
--   closed recovered two mode (Discrete.Protocol.Transfer)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Transfer` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.closed_recovered_two_mode`) establishes the following result: Actual flagged comparison, with no cutoff or symmetry premise on ψ.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 13, importing 18 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.closed_recovered_two_mode` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.closed_recovered_two_mode (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s) (ha : T.a ^ 2 ≤ T.h) (L : Levels m →L[ℂ] Levels m) (hL : T.DiskBound s L) (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive) (hk : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1) (ψ : Joint n (CanonicalCopy n)) : Integrable (retainedDensity T L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary ψ) ∧ reta...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Transfer.lean#L70-L82

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_ad.hex_fe.Def_CVQKD_Discrete_Protocol_Transfer
import Definitions.hex_e6.hex_ae.Def_CVQKD_Discrete_Protocol_Transport
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The full physical bad-score estimate for any measurable part of
the compact coherent resolution. The coefficient norm remains local. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ} (T : OpticalTilt)
open CVQKD.TraceClass
variable {m l K : ℕ} {η : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem CVQKD.Discrete.closed_recovered_two_mode (T : ScoreTest n m l) {s : ℝ} (hs : 0 ≤ s)
    (ha : T.a ^ 2 ≤ T.h) (L : Levels m →L[ℂ] Levels m)
    (hL : T.DiskBound s L) (ρ : TC (Joint n E)) (hρ : ρ.val.IsPositive)
    (hk : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (ψ : Joint n (CanonicalCopy n)) :
    Integrable (retainedDensity T L (recoveryChannel n K ρ e₀)
      (fixedEnsemble n K).unitary ψ) ∧
    retainedMass T L (recoveryChannel n K ρ e₀) (fixedEnsemble n K).unitary ψ ≤
      Real.exp (T.exponent s) * twoModeForm s T.h T.a ψ := by sorry
