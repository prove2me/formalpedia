-- Prove2me | Theorems.hex_d2.hex_44.Thm_PositivityTheory_Rg_BcB_CG_GelP_hasFDerivAt_Iop
-- name    : PositivityTheory.Rg.BcB.CG.GelP.hasFDerivAt_Iop
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:52:37.758588+00:00
-- url     : https://prove2.me/theorems/d2441bfd-f552-5098-9bfa-6600206cba33
-- title:
--   Gel P: has FDeriv At Iop
-- statement:
--   The Gel P construction uses the has FDeriv At Iop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/KernelDerivativeFarZero.lean#L64-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/KernelDerivativeFarZero.lean#L64-L122

import Definitions.hex_92.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_64.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionEquivariantStatement
import Definitions.hex_f6.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeCalculusHoldsStatement
import Definitions.hex_35.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_KernelDerivativeFarZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.GelP
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {U : Set H} (hU : IsOpen U) {l : H → ℝ} (hl : ContinuousOn l U)
variable [ProperSpace H] {Γ : Type} [TopologicalSpace Γ] [T2Space Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ]
  [BorelSpace Γ] (μ : Measure Γ) [IsFiniteMeasureOnCompacts μ] {v : Γ → H} (hv : Continuous v) (hvU : ∀ y, v y ∈ U)
  (hlc : ∀ R, IsCompact {y | l (v y) ≤ R})
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {φ : Γ → B} (hφ : Continuous φ)
include hU hl hv hvU hlc hφ

theorem PositivityTheory.Rg.BcB.CG.GelP.hasFDerivAt_Iop {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (L : A →L[ℝ] B →L[ℝ] W) {K : H → H → A} (hK : Good U l K) {x₀ : H} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ y, L (K x (v y)) (φ y) ∂μ) (∫ y, L.precompL H (D1 K x₀ (v y)) (φ y) ∂μ) x₀ := by sorry
