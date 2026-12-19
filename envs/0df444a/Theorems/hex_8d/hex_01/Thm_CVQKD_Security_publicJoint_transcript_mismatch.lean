-- Prove2me | Theorems.hex_8d.hex_01.Thm_CVQKD_Security_publicJoint_transcript_mismatch
-- name    : CVQKD.Security.publicJoint_transcript_mismatch
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:09.678139+00:00
-- url     : https://prove2.me/theorems/8d014d0e-72ad-5f34-ac79-87d292ecb8d7
-- title:
--   public Joint transcript mismatch (Security.ClassicalProducts)
-- statement:
--   In the `CVQKD.Security.ClassicalProducts` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Security.publicJoint_transcript_mismatch`) establishes the following result: Actual unequal-key probability in the flat transcript representation.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 4 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Security.publicJoint_transcript_mismatch` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Security.publicJoint_transcript_mismatch (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → C → HermitianTC E) : (∑ jc : (F × (K × K)) × C, if jc.1.2.1 = jc.1.2.2 then 0 else realTrace (publicJointBlocks p h (fun zz => ρ zz jc.2) jc.1)) = publicMismatchMass p h (fun zz => diagonalAssembly (ρ zz))`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Security/ClassicalProducts.lean#L113-L128

import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

noncomputable section
/-! Exact regrouping of finite classical transcript blocks. These are norm
and operator equalities; no public message is removed or charged a factor. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {J C Z K F E : Type*} [Fintype J] [Fintype C] [Fintype Z]
  [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Security.publicJoint_transcript_mismatch (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) :
    (∑ jc : (F × (K × K)) × C, if jc.1.2.1 = jc.1.2.2 then 0 else
      realTrace (publicJointBlocks p h (fun zz => ρ zz jc.2) jc.1)) =
      publicMismatchMass p h (fun zz => diagonalAssembly (ρ zz)) := by sorry
