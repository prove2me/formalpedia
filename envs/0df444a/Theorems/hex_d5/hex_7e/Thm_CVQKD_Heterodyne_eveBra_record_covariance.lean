-- Prove2me | Theorems.hex_d5.hex_7e.Thm_CVQKD_Heterodyne_eveBra_record_covariance
-- name    : CVQKD.Heterodyne.eveBra_record_covariance
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:09.042007+00:00
-- url     : https://prove2.me/theorems/d57ec5d0-b7bd-5e7c-b871-145c52dfc49f
-- title:
--   eve Bra record covariance (Heterodyne.Bra)
-- statement:
--   In the `CVQKD.Heterodyne.Bra` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Heterodyne.eveBra_record_covariance`) establishes the following result: The recorded optical bra transforms by the same U on X and Y.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 10 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Heterodyne.eveBra_record_covariance` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Heterodyne.eveBra_record_covariance (n : ℕ) (U : ModeUnitary n) (x y : Outcome n) : (eveBra (E := E) (opticalCoherent (recordAmplitude n (outcomeAction n U x) (outcomeAction n U y)))).comp (eveABAction n U).toLinearIsometry.toContinuousLinearMap = eveBra (opticalCoherent (recordAmplitude n x y))`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Heterodyne/Bra.lean#L81-L88

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_2c.hex_5a.Def_CVQKD_TraceClass_Separable
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Actual optical ket insertion and retained-Eve bra in completed occupation
coordinates. The maps act on the entire Hilbert tensor representation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Topology Classical
open Filter TopologicalSpace
open CVQKD
open CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.Invariant CVQKD.VirtualSymmetry
variable {M E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Heterodyne.eveBra_record_covariance (n : ℕ) (U : ModeUnitary n) (x y : Outcome n) :
    (eveBra (E := E) (opticalCoherent
      (recordAmplitude n (outcomeAction n U x) (outcomeAction n U y)))).comp
        (eveABAction n U).toLinearIsometry.toContinuousLinearMap =
      eveBra (opticalCoherent (recordAmplitude n x y)) := by sorry
