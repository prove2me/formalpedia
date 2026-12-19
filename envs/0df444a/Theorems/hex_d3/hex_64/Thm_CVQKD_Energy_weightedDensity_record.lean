-- Prove2me | Theorems.hex_d3.hex_64.Thm_CVQKD_Energy_weightedDensity_record
-- name    : CVQKD.Energy.weightedDensity_record
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:24.871183+00:00
-- url     : https://prove2.me/theorems/d36406b9-4fcb-5e3b-bf98-a35c3135a86c
-- title:
--   weighted Density record (Energy.RecordedTruncation)
-- statement:
--   In the `CVQKD.Energy.RecordedTruncation` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.weightedDensity_record`) establishes the following result: Pointwise identity with the established density, including the exact π power.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 12 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.weightedDensity_record` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.weightedDensity_record (n : ℕ) (A : Set (Records n)) (T : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Records n) : weightedDensity (ABModes n) (recordAcceptanceWeight n A) T (recordAmplitude n z.1 z.2) = acceptedDensity n A T z`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/RecordedTruncation.lean#L40-L52

import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_31.hex_f1.Def_CVQKD_Energy_RecordedTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Specialization to the unchanged honest records X and Y. The established
real isometry `(x,y) ↦ (x,conj y)` supplies both the norm and ordinary-volume
identities. The output is exactly the existing acceptedDensity. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Energy.weightedDensity_record (n : ℕ) (A : Set (Records n))
    (T : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Records n) :
    weightedDensity (ABModes n) (recordAcceptanceWeight n A) T
      (recordAmplitude n z.1 z.2) = acceptedDensity n A T z := by sorry
