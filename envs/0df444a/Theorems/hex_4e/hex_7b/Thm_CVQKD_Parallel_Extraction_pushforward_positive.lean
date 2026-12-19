-- Prove2me | Theorems.hex_4e.hex_7b.Thm_CVQKD_Parallel_Extraction_pushforward_positive
-- name    : CVQKD.Parallel.Extraction.pushforward_positive
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:42.396101+00:00
-- url     : https://prove2.me/theorems/4e7baaa6-bd5e-524f-be0a-8ae9efb9131d
-- title:
--   pushforward positive (Parallel.Extraction.PublicBlocks)
-- statement:
--   In the `CVQKD.Parallel.Extraction.PublicBlocks` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.pushforward_positive`) establishes the formalized property **pushforward positive** within the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification framework.
--
--   Module context: The literal public-seed state and the finite retained-transcript interface. All classical flags are actual orthogonal Hilbert blocks.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 8 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.pushforward_positive` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.pushforward_positive (h : Z → K) (ω : Z → HermitianTC E) (hω : ∀ z, Positive (ω z)) (k : K) : Positive (pushforward h ω k)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/PublicBlocks.lean#L35-L45

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section
/-! The literal public-seed state and the finite retained-transcript interface.
All classical flags are actual orthogonal Hilbert blocks. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {Z K F E C : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [Fintype K]

theorem CVQKD.Parallel.Extraction.pushforward_positive (h : Z → K) (ω : Z → HermitianTC E)
    (hω : ∀ z, Positive (ω z)) (k : K) : Positive (pushforward h ω k) := by sorry
