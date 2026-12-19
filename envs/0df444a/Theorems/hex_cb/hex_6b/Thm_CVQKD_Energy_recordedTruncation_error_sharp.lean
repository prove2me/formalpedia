-- Prove2me | Theorems.hex_cb.hex_6b.Thm_CVQKD_Energy_recordedTruncation_error_sharp
-- name    : CVQKD.Energy.recordedTruncation_error_sharp
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:24.208673+00:00
-- url     : https://prove2.me/theorems/cb6b7746-ecba-5ce4-8d3b-0eceb6d0ab04
-- title:
--   recorded Truncation error sharp (Amplitude.EnergySharp)
-- statement:
--   In the `CVQKD.Amplitude.EnergySharp` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.recordedTruncation_error_sharp`) establishes the following result: The sharper error for the literal unnormalised accepted X,Y output, including the unchanged record conjugation and ordinary-volume measure.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 6, importing 11 definition bundles and 7 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.recordedTruncation_error_sharp` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.recordedTruncation_error_sharp (n : ℕ) (hn : 1 ≤ n) (K : ℕ) {R : ℝ} (hR : 0 ≤ R) {A : Set (Records n)} (hA : MeasurableSet A) (hB : ∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R) {T : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hT : Positive T) (ht : realTrace T ≤ 1) : (∫ z, ‖acceptedDensity n A T z - acceptedDensity n A (photonTruncate K T) z‖ ∂recordMeasure n) ≤ 2 * Real.sqrt (photonBallTail (2...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/EnergySharp.lean#L86-L102

import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_31.hex_f1.Def_CVQKD_Energy_RecordedTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Sharper accepted-output energy error by exact positive polarization.
The weighted density has multiplier a (equivalently sqrt(a) on amplitudes).
The proof applies directly to arbitrary mixed trace-class inputs. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
variable {M E : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem CVQKD.Energy.recordedTruncation_error_sharp (n : ℕ) (hn : 1 ≤ n) (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {A : Set (Records n)} (hA : MeasurableSet A)
    (hB : ∀ z ∈ A, ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R)
    {T : HermitianTC (EveSpace (Occupation (ABModes n)) E)} (hT : Positive T) (ht : realTrace T ≤ 1) :
    (∫ z, ‖acceptedDensity n A T z - acceptedDensity n A (photonTruncate K T) z‖ ∂recordMeasure n) ≤
      2 * Real.sqrt (photonBallTail (2 * n) (K + 1) R) := by sorry
