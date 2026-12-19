-- Prove2me | Theorems.hex_d6.hex_0d.Thm_CVQKD_HolevoScore_KernelProtocol_decodedBlocks_diagonal
-- name    : CVQKD.HolevoScore.KernelProtocol.decodedBlocks_diagonal
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:28:33.951184+00:00
-- url     : https://prove2.me/theorems/d60db2e8-cbfb-5f3d-896e-be44afcb9e37
-- title:
--   decoded Blocks diagonal (HolevoScore.Kernel.GoodDiagonal)
-- statement:
--   In the `CVQKD.HolevoScore.Kernel.GoodDiagonal` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.HolevoScore.KernelProtocol.decodedBlocks_diagonal`) establishes the following result: Actual raw-equality blocks are exactly the existing good classical kernel; the identity applies to the real field and to the same filtered witness.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 2, importing 21 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.HolevoScore.KernelProtocol.decodedBlocks_diagonal` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.HolevoScore.KernelProtocol.decodedBlocks_diagonal (w : Records n → HermitianTC E) (z : RawTargets n) : P.decodedBlocks w (z,z) = diagonalAssembly (fun Q => P.goodKernel.mapDensity w (recordMeasure n) (z,Q))`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/GoodDiagonal.lean#L18-L38

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_d3.hex_06.Def_CVQKD_HolevoScore_Kernel_Joint
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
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
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.HolevoScore
open CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Security CVQKD.Parallel.Extraction
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
omit [SeparableSpace E]

theorem CVQKD.HolevoScore.KernelProtocol.decodedBlocks_diagonal (w : Records n → HermitianTC E) (z : RawTargets n) :
    P.decodedBlocks w (z,z) = diagonalAssembly (fun Q =>
      P.goodKernel.mapDensity w (recordMeasure n) (z,Q)) := by sorry
