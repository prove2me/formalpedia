-- Prove2me | Theorems.hex_77.hex_50.Thm_CVQKD_V035Parallel_Classical_joint_extraction
-- name    : CVQKD.V035Parallel.Classical.joint_extraction
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:28.885609+00:00
-- url     : https://prove2.me/theorems/775049f6-8cd5-5b17-8e14-ef96a4cd7005
-- title:
--   joint extraction (V035Parallel.Classical.Extraction)
-- statement:
--   In the `CVQKD.V035Parallel.Classical.Extraction` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.V035Parallel.Classical.joint_extraction`) establishes the following result: The sharp classical extraction endpoint, before substituting the concrete protocol's proved good-map, leakage, and verification bounds.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 11 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.V035Parallel.Classical.joint_extraction` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.V035Parallel.Classical.joint_extraction (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (hh : TwoUniversal p h) (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (ρ : Z × Z → HermitianTC E) (good W : Z → HermitianTC E) (σ : HermitianTC E) (a d εbad : ℝ) (hW : ∀ z, Positive (W z)) (hσ : Positive σ) (hσtr : realTrace σ ≤ 1) (ha : 0 ≤ a) (hdom : ∀ z, Positive (a • σ - W z)) (hmass : (∑ z, realTrace (...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/V035Parallel/Classical/Extraction.lean#L157-L175

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_ae.hex_b7.Def_CVQKD_V035Parallel_Classical_Extraction

noncomputable section
/-! The v0.35 good/bad joint-key argument.  All norms are the existing
Hermitian trace norms. The accepted state remains subnormalised, and the
ideal always has its actual public/Eve marginal. No optical premise is used
in these general classical processing theorems. -/
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical ComplexOrder
open CVQKD
open CVQKD.V035Parallel
open CVQKD.V035Parallel.Classical
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD.Parallel.Extraction CVQKD.Security
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.V035Parallel.Classical.joint_extraction (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h) (ell : ℕ)
    (hcard : Fintype.card K = 2 ^ ell)
    (ρ : Z × Z → HermitianTC E) (good W : Z → HermitianTC E)
    (σ : HermitianTC E) (a d εbad : ℝ)
    (hW : ∀ z, Positive (W z)) (hσ : Positive σ) (hσtr : realTrace σ ≤ 1)
    (ha : 0 ≤ a) (hdom : ∀ z, Positive (a • σ - W z))
    (hmass : (∑ z, realTrace (W z)) ≤ 1)
    (hd : blockNorm (fun z => good z - W z) ≤ d)
    (hbad : blockNorm (fun zz => ρ zz - copyKey good zz) ≤ εbad) :
    (1 / 2 : ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ ≤
      d + εbad + (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * a) := by sorry
