-- Prove2me | Theorems.hex_88.hex_4a.Thm_CVQKD_Amplitude_synthesis_sub_ae
-- name    : CVQKD.Amplitude.synthesis_sub_ae
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:26.490484+00:00
-- url     : https://prove2.me/theorems/884acf69-f76a-5d5a-98c2-ea54972dca14
-- title:
--   synthesis sub ae (Amplitude.Synthesis)
-- statement:
--   In the `CVQKD.Amplitude.Synthesis` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Amplitude.synthesis_sub_ae`) establishes the formalized property **synthesis sub ae** within the Gaussian pointwise amplitude certificates and Gaussian-frame constructions framework.
--
--   Module context: Coherent synthesis of explicitly aligned Hilbert fields. The common exceptional set consists of square-integrable fibers; operator order is then proved for every vector on each such fiber.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Amplitude.synthesis_sub_ae` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Amplitude.synthesis_sub_ae [SFinite μ] [SFinite ν] {a : X → ℂ} {f g : X × Y → H} (ha : MemLp a 2 μ) (hf : MemLp f 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν)) : synthesis a (f-g) μ =ᵐ[ν] synthesis a f μ - synthesis a g μ`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/Synthesis.lean#L77-L85

import Definitions.hex_ef.hex_b6.Def_CVQKD_Amplitude_Fields
import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral

noncomputable section
/-! Coherent synthesis of explicitly aligned Hilbert fields. The common
exceptional set consists of square-integrable fibers; operator order is then
proved for every vector on each such fiber. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder
open CVQKD
open CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {H X Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
omit [CompleteSpace H]

theorem CVQKD.Amplitude.synthesis_sub_ae [SFinite μ] [SFinite ν]
    {a : X → ℂ} {f g : X × Y → H} (ha : MemLp a 2 μ)
    (hf : MemLp f 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν)) :
    synthesis a (f-g) μ =ᵐ[ν] synthesis a f μ - synthesis a g μ := by sorry
