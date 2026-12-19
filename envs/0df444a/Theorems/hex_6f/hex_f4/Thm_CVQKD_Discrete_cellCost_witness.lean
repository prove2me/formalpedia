-- Prove2me | Theorems.hex_6f.hex_f4.Thm_CVQKD_Discrete_cellCost_witness
-- name    : CVQKD.Discrete.cellCost_witness
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:18:32.92082+00:00
-- url     : https://prove2.me/theorems/6ff4a1e0-65b9-54fc-a6e7-b6b78f13eeca
-- title:
--   cell Cost witness (Discrete.Matching.Cost)
-- statement:
--   In the `CVQKD.Discrete.Matching.Cost` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.cellCost_witness`) establishes the formalized property **cell Cost witness** within the reconciliation coding, Bob's pretest, Alice's certification, cell decompositions, and leakage accounting framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 8 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.cellCost_witness` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.cellCost_witness (hn : 4 ∣ n) (q : Quantization) (g : Sample n m → HermitianTC E) {A : ℝ} {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m)) (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x)) (hm : (∫ x, realTrace (f x) ∂sampleMeasure n m) ≤ 1) (hc : CellBound hn q f A) : cellCost hn q g A ≤ ∫ x, ‖g x - f x‖ ∂sampleMeasure n m`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/Cost.lean#L37-L45

import Definitions.hex_9e.hex_0e.Def_CVQKD_Discrete_Matching_Cost
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Discrete.cellCost_witness (hn : 4 ∣ n) (q : Quantization) (g : Sample n m → HermitianTC E)
    {A : ℝ} {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x))
    (hm : (∫ x, realTrace (f x) ∂sampleMeasure n m) ≤ 1) (hc : CellBound hn q f A) :
    cellCost hn q g A ≤ ∫ x, ‖g x - f x‖ ∂sampleMeasure n m := by sorry
