-- Prove2me | Theorems.hex_c6.hex_d2.Thm_CVQKD_Batched_decodedKernel_mapDensity_relabel
-- name    : CVQKD.Batched.decodedKernel_mapDensity_relabel
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:28:55.75103+00:00
-- url     : https://prove2.me/theorems/c6d28318-473e-566a-94b8-fd61798271c9
-- title:
--   decoded Kernel map Density relabel (Batched.Protocol)
-- statement:
--   In the `CVQKD.Batched.Protocol` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Batched.decodedKernel_mapDensity_relabel`) establishes the following result: Equality of the full accepted Eve operators, with both raw strings, for every input density. No Gaussian or independence premise on that density.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 19 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Batched.decodedKernel_mapDensity_relabel` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Batched.decodedKernel_mapDensity_relabel (w : Records n → HermitianTC E) (a z : RawTargets n) (Q : Batch P) : (decodedKernel P).mapDensity w (recordMeasure n) (a,(z,Q)) = P.decodedKernel.mapDensity w (recordMeasure n) (a,(z,transcriptEquiv P Q))`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Batched/Protocol.lean#L191-L201

import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_d3.hex_06.Def_CVQKD_HolevoScore_Kernel_Joint
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The v0.25 classical map. Bob's complete batch precedes Alice's fixed
decoder. All rejections after that batch have one public form. The reused
`KernelProtocol` contains fixed protocol data, not the old message schedule. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Batched
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Security
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
open scoped CVQKD.Batched.LocalInst_CVQKD_Batched_Protocol
omit [CompleteSpace E] [SeparableSpace E]

theorem CVQKD.Batched.decodedKernel_mapDensity_relabel (w : Records n → HermitianTC E)
    (a z : RawTargets n) (Q : Batch P) :
    (decodedKernel P).mapDensity w (recordMeasure n) (a,(z,Q)) =
      P.decodedKernel.mapDensity w (recordMeasure n) (a,(z,transcriptEquiv P Q)) := by sorry
