-- Prove2me | Theorems.hex_b0.hex_7b.Thm_CVQKD_Channels_finiteSourceOutput_trace
-- name    : CVQKD.Channels.finiteSourceOutput_trace
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:49.406892+00:00
-- url     : https://prove2.me/theorems/b07b2294-e4a9-54d2-b28a-011d1ac4764a
-- title:
--   finite Source Output trace (Channels.SourceSeries)
-- statement:
--   In the `CVQKD.Channels.SourceSeries` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Channels.finiteSourceOutput_trace`) establishes the formalized property **finite Source Output trace** within the whole-block trace-class CPTP attack channels and prepare-and-measure density models framework.
--
--   Module context: The actual mixed retained-Alice source is first constructed in complete bounded operators. Positivity and its exact positive trace will establish its membership in trace class, without assuming that subtype complete.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 8 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Channels.finiteSourceOutput_trace` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Channels.finiteSourceOutput_trace (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) : trace (finiteSourceOutput n p N L) = ((∑ d ∈ cutoffSet (Fin n) L, ‖sourceCoeff n p d‖ ^ 2 : ℝ) : ℂ)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Channels/SourceSeries.lean#L85-L95

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_85.hex_ed.Def_CVQKD_Channels_SourceApproximation
import Definitions.hex_95.hex_c1.Def_CVQKD_Channels_SourceSeries
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic

noncomputable section
/-! The actual mixed retained-Alice source is first constructed in complete
bounded operators. Positivity and its exact positive trace will establish its
membership in trace class, without assuming that subtype complete. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter
open CVQKD
open CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {G : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem CVQKD.Channels.finiteSourceOutput_trace (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L : ℕ) :
    trace (finiteSourceOutput n p N L) =
      ((∑ d ∈ cutoffSet (Fin n) L, ‖sourceCoeff n p d‖ ^ 2 : ℝ) : ℂ) := by sorry
