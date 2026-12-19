-- Prove2me | Theorems.hex_7d.hex_83.Thm_CVQKD_Security_publicMismatchMass_eq_blocks
-- name    : CVQKD.Security.publicMismatchMass_eq_blocks
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:09.529392+00:00
-- url     : https://prove2.me/theorems/7d83f316-ce92-5d8e-89f8-ee3c93303f4d
-- title:
--   public Mismatch Mass eq blocks (Security.PublicKeys)
-- statement:
--   In the `CVQKD.Security.PublicKeys` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Security.publicMismatchMass_eq_blocks`) establishes the following result: This is the trace of the actual unequal-key blocks, hence an unconditional subnormalised probability, with the independent seed included.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Security.publicMismatchMass_eq_blocks` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Security.publicMismatchMass_eq_blocks (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) : publicMismatchMass p h ρ = ∑ f, ∑ b, ∑ a, if a = b then 0 else realTrace (publicJointBlocks p h ρ (f,(a,b)))`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Security/PublicKeys.lean#L128-L143

import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! Common public hashing of the actual pair of raw strings. Every finite
public record may remain inside the arbitrary retained Hilbert block E. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [DecidableEq Z]

theorem CVQKD.Security.publicMismatchMass_eq_blocks (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → HermitianTC E) :
    publicMismatchMass p h ρ =
      ∑ f, ∑ b, ∑ a, if a = b then 0 else realTrace (publicJointBlocks p h ρ (f,(a,b))) := by sorry
