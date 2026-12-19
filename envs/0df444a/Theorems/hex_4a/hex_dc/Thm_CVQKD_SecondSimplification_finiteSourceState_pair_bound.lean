-- Prove2me | Theorems.hex_4a.hex_dc.Thm_CVQKD_SecondSimplification_finiteSourceState_pair_bound
-- name    : CVQKD.SecondSimplification.finiteSourceState_pair_bound
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:17:37.916318+00:00
-- url     : https://prove2.me/theorems/4adc7b06-3e04-5f0d-ae0a-13fff3fa0a7f
-- title:
--   finite Source State pair bound (SecondSimplification.SourceFinite)
-- statement:
--   In the `CVQKD.SecondSimplification.SourceFinite` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.SecondSimplification.finiteSourceState_pair_bound`) establishes the formalized property **finite Source State pair bound** within the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions framework.
--
--   Module context: Finite-ancillary contraction for the literal source cutoffs. Every channel action here is the existing finite amplification; no infinite amplification, dilation or source-replacement conclusion is assumed.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 11 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.SecondSimplification.finiteSourceState_pair_bound` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.SecondSimplification.finiteSourceState_pair_bound (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G) (L M : ℕ) : ‖finiteSourceState n p N L - finiteSourceState n p N M‖ ≤ ‖rankOneHermitian (evePhotonCutoff L (source n p)) - rankOneHermitian (evePhotonCutoff M (source n p))‖`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/SourceFinite.lean#L144-L159

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_f1.hex_86.Def_CVQKD_Channels_SourceConvergence
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_3b.hex_fb.Def_CVQKD_SecondSimplification_SourceFinite
import Definitions.hex_44.hex_29.Def_CVQKD_SecondSimplification_TraceNormCompleteness
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

noncomputable section
/-! Finite-ancillary contraction for the literal source cutoffs. Every channel
action here is the existing finite amplification; no infinite amplification,
dilation or source-replacement conclusion is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement CVQKD.Energy CVQKD.VirtualSymmetry ContinuousLinearMap
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem CVQKD.SecondSimplification.finiteSourceState_pair_bound (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) (L M : ℕ) :
    ‖finiteSourceState n p N L - finiteSourceState n p N M‖ ≤
      ‖rankOneHermitian (evePhotonCutoff L (source n p)) -
        rankOneHermitian (evePhotonCutoff M (source n p))‖ := by sorry
