-- Prove2me | Theorems.hex_d3.hex_fe.Thm_CVQKD_Discrete_Instrument_mean_order
-- name    : CVQKD.Discrete.Instrument.mean_order
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:21:21.239138+00:00
-- url     : https://prove2.me/theorems/d3fe0cba-5a05-5e20-8925-37f1c750acf0
-- title:
--   mean order (Discrete.Assembly.Order)
-- statement:
--   In the `CVQKD.Discrete.Assembly.Order` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.Instrument.mean_order`) establishes the formalized property **mean order** within the assembly of rotated/filtered waves, Jensen/mixture estimates, and combined record bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 10 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.Instrument.mean_order` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.Instrument.mean_order [Fintype I] [SeparableSpace E] (D : Instrument H J E) (w : I → J → X → H) (hb : MemLp b 2 μ) (hw : ∀ i j, MemLp (w i j) 2 μ) {c : ℝ} (hc : (∫ t, ‖b t‖^2 ∂μ) ≤ c) {g : X → HermitianTC E} (hi : Integrable g μ) (hp : ∀ᵐ t ∂μ, Positive (g t)) (h : ∀ᵐ t ∂μ, operator (∑ i, D.emit (fun j => w i j t)) ≤ operator (g t)) : operator (∑ i, D.emit (coherentArray μ b (w i))) ≤ c • op...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Order.lean#L93-L118

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_ae.hex_4f.Def_CVQKD_Discrete_Assembly_Order
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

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
variable {b : X → ℂ} {v : J → X → H}

theorem CVQKD.Discrete.Instrument.mean_order [Fintype I] [SeparableSpace E]
    (D : Instrument H J E) (w : I → J → X → H)
    (hb : MemLp b 2 μ) (hw : ∀ i j, MemLp (w i j) 2 μ)
    {c : ℝ} (hc : (∫ t, ‖b t‖^2 ∂μ) ≤ c)
    {g : X → HermitianTC E} (hi : Integrable g μ) (hp : ∀ᵐ t ∂μ, Positive (g t))
    (h : ∀ᵐ t ∂μ, operator (∑ i, D.emit (fun j => w i j t)) ≤ operator (g t)) :
    operator (∑ i, D.emit (coherentArray μ b (w i))) ≤ c • operator (densityIntegral g μ) := by sorry
