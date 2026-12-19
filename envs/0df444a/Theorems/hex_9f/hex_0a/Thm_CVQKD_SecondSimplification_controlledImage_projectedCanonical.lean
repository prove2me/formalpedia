-- Prove2me | Theorems.hex_9f.hex_0a.Thm_CVQKD_SecondSimplification_controlledImage_projectedCanonical
-- name    : CVQKD.SecondSimplification.controlledImage_projectedCanonical
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:24:50.109062+00:00
-- url     : https://prove2.me/theorems/9f0ad6aa-57fb-5db6-9ad2-5120779c013a
-- title:
--   controlled Image projected Canonical (SecondSimplification.ProjectedWitness)
-- statement:
--   In the `CVQKD.SecondSimplification.ProjectedWitness` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.SecondSimplification.controlledImage_projectedCanonical`) establishes the following result: Both honest records are undone on the finite flag before its positive blocks are summed. Only the true canonical field is recovered exactly.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 3, importing 17 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.SecondSimplification.controlledImage_projectedCanonical` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.SecondSimplification.controlledImage_projectedCanonical (n K : ℕ) (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive) (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1) (A : Set (Outcome n × Outcome n)) (hA : ∀ (j : Flag n K) z, z ∈ A ↔ (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A) (z : Outcome n × Outcome n) : controlledImage n (fixedEnsembl...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/ProjectedWitness.lean#L92-L111

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_2a.hex_da.Def_CVQKD_SecondSimplification_ProjectedRecovery
import Definitions.hex_35.hex_1e.Def_CVQKD_SecondSimplification_ProjectedWitness
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt

noncomputable section
/-! The globally mass-corrected amplitude witness enters recovery through
actual canonical-copy projection. The reference loses exactly the projected
mass; it is never completed with a fallback or normalised by parameter. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Heterodyne CVQKD.Invariant CVQKD.Integration CVQKD.Amplitude ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.SecondSimplification.controlledImage_projectedCanonical (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (A : Set (Outcome n × Outcome n))
    (hA : ∀ (j : Flag n K) z, z ∈ A ↔
      (recordAction n ((fixedEnsemble n K).unitary j)).symm z ∈ A)
    (z : Outcome n × Outcome n) :
    controlledImage n (fixedEnsemble n K).unitary (physicalRecoveryCLM n K ρ hρ hs e0 he0)
      (projectedCanonicalDensity n K A (ofPositive ρ hρ)) z =
        acceptedDensity n A (ofPositive ρ hρ) z := by sorry
