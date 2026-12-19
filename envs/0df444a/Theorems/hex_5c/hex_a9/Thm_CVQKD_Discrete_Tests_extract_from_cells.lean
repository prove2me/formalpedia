-- Prove2me | Theorems.hex_5c.hex_a9.Thm_CVQKD_Discrete_Tests_extract_from_cells
-- name    : CVQKD.Discrete.Tests.extract_from_cells
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:28:18.150223+00:00
-- url     : https://prove2.me/theorems/5ca9108b-68d2-507f-ab88-5bc2566edc4c
-- title:
--   extract from cells (Discrete.Projection.Extract)
-- statement:
--   In the `CVQKD.Discrete.Projection.Extract` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.Tests.extract_from_cells`) establishes the formalized property **extract from cells** within the filtered-wave projections, trace bounds, thermal/filter test criteria, and witness extraction framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 15, importing 26 definition bundles and 9 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.Tests.extract_from_cells` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.Tests.extract_from_cells (D : Code n m t q) {B d : ℝ} (hB : 0 < B) {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m)) (hq : ∀ z, Positive (f z)) (hm : totalTrace (sampleMeasure n m) f ≤ 1) (hc : CellBound D.blocks q f B) (hd : (∫ z, ‖dataField P.score C M N z - f z‖ ∂sampleMeasure n m) ≤ d) (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag) (hv : Two...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Projection/Extract.lean#L27-L64

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_33.hex_f6.Def_CVQKD_Discrete_Matching_Charge
import Definitions.hex_fa.hex_89.Def_CVQKD_Discrete_Matching_Code
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_44.hex_41.Def_CVQKD_Discrete_Projection_Physical
import Definitions.hex_f5.hex_fc.Def_CVQKD_Discrete_Projection_Witness
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_d5.hex_30.Def_CVQKD_Discrete_Protocol_Parameters
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_b9.hex_fc.Def_CVQKD_Discrete_Protocol_Raw
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {K : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) (e : E) (he : ‖e‖ = 1)
  [SeparableSpace E]
variable {V Tag Key F A : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F] [Fintype A]
  [DecidableEq Tag] [DecidableEq Key] [Nonempty Key] {q : Quantization} {t : ℕ}

theorem CVQKD.Discrete.Tests.extract_from_cells (D : Code n m t q) {B d : ℝ} (hB : 0 < B)
    {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hq : ∀ z, Positive (f z)) (hm : totalTrace (sampleMeasure n m) f ≤ 1)
    (hc : CellBound D.blocks q f B)
    (hd : (∫ z, ‖dataField P.score C M N z - f z‖ ∂sampleMeasure n m) ≤ d)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → RawTargets n → Key) (hh : TwoUniversal p h)
    (abort : A → HermitianTC (Blocks (Public n t q V Tag) E))
    (ell r : ℕ) (hkey : Fintype.card Key = 2^ell)
    (htag : Fintype.card Tag = 2^r) {ε : ℝ} (hε : 0 < ε)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - Real.logb 2 B - (t : ℝ) -
      (r : ℝ) - 2 * Real.logb 2 (1 / ε)) :
    let R := D.checked P.score w hw tag
    jointError p h (rawPair R (sampleMeasure n m) (fullData C N)) abort ≤
      ((2 : ℝ)^r)⁻¹ + d + ε/2 := by sorry
