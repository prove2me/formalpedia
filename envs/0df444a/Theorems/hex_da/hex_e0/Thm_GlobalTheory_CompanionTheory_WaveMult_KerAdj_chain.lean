-- Prove2me | Theorems.hex_da.hex_e0.Thm_GlobalTheory_CompanionTheory_WaveMult_KerAdj_chain
-- name    : GlobalTheory.CompanionTheory.WaveMult.KerAdj.chain
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:08:13.551505+00:00
-- url     : https://prove2.me/theorems/dae07f97-1f33-56c4-a5bf-c77340df2e00
-- title:
--   Ker Adj: chain
-- statement:
--   The Ker Adj construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelDecomposition.lean#L169-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelDecomposition.lean#L169-L221

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_06.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelExistence
import Definitions.hex_aa.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyEqOfAgreeGLs
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqSumOfKernel
import Definitions.hex_0e.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralLeft
import Definitions.hex_b0.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionOrthCptZero
import Definitions.hex_f5.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveCptBoundedTime
import Definitions.hex_25.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorPairingAdjointStatement
import Definitions.hex_38.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WavePairingTimeSymmetryStatement
import Definitions.hex_63.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorPreservesWaveStatement
import Definitions.hex_e8.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterOperatorCommutesIntegralStatement
import Definitions.hex_64.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionEquivariantStatement
import Definitions.hex_92.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelAdjointRegularStatement
import Definitions.hex_3e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeAverageIsWaveStatement
import Definitions.hex_ca.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.KerAdj
variable {n : ℕ}
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]

theorem GlobalTheory.CompanionTheory.WaveMult.KerAdj.chain (hL : LgFacts) (hU : Unimod) (hR : RCalc) (hS : WaveSpeed) (hE : WaveEx) {E : KMod n}
    {w : List (Bool × ℕ)} {g : ℝ → ℝ} {T : ℝ} {k : Mat n → (E.V →L[ℂ] E.V)}
    (hb : IsBump g T) (hk : IsKer μ E w g k) {N : ℕ} {c : Fin N → ℂ}
    {w₁ : Fin N → List (Bool × ℕ)} {K : Fin N → Mat n → (E.V →L[ℂ] E.V)}
    (hw : ∀ a b : Mat n → E.V, ContDiffOn ℝ ∞ a (GLs n) → ContDiffOn ℝ ∞ b (GLs n) → Cpt a → Cpt b →
      ∫ y : G n, ⟪zOp w a y.val, b y.val⟫_ℂ ∂μ = ∑ i, c i * ∫ y : G n, ⟪a y.val, zOp (w₁ i) b y.val⟫_ℂ ∂μ)
    (hK : ∀ i, IsKer μ E (w₁ i) g (K i)) {f h : Mat n → E.V} (hf : f ∈ CE E) (cf : Cpt f)
    (hh : h ∈ CE E) (ch : Cpt h) :
    (haveI := FiniteDimensional.complete ℂ E.V
     ∫ y : G n, ⟪act μ E (fun y => ContinuousLinearMap.adjoint (k y⁻¹)) f y.val, h y.val⟫_ℂ ∂μ
      = ∑ i, conj (c i) * ∫ y : G n, ⟪act μ E (K i) f y.val, h y.val⟫_ℂ ∂μ) := by sorry
