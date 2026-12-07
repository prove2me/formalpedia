-- Prove2me | Theorems.hex_bf.hex_6d.Thm_PositivityTheory_Rg_BcB_CG_GelP_gel_eigen_of_act
-- name    : PositivityTheory.Rg.BcB.CG.GelP.gel_eigen_of_act
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:50:32.789487+00:00
-- url     : https://prove2.me/theorems/bf6db004-cadb-5fb6-b3e6-0104bcc8545d
-- title:
--   Gel P: gel eigen of act
-- statement:
--   The Gel P construction uses the gel eigen of act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/KernelDerivativeFarZero.lean#L248-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/KernelDerivativeFarZero.lean#L248-L281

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
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {M : KMod n} {k : Mat n → (M.V →L[ℂ] M.V)} {val : Inf n → ℂ} {T : ℝ}

theorem PositivityTheory.Rg.BcB.CG.GelP.gel_eigen_of_act (hW : WaveEx) {k' : Mat n → (M.V →L[ℂ] M.V)} {g : ℝ → ℝ} {s : Bool} {m : ℕ}
    (hk : IsKer μ M [] g k) (hk' : IsKer μ M [(s, m)] g k') (hkm : IsMult μ M k val T) {F : Mat n → M.V}
    (hF : F ∈ CE M) (hFc : ContinuousOn F (GLs n)) (e : M.V) {A : Mat n → ℂ} {c c' : ℂ} (hc : c ≠ 0)
    (hA : ∀ x ∈ GLs n, c * A x = ⟪e, act μ M k F x⟫_ℂ) (hA' : ∀ x ∈ GLs n, c' * A x = ⟪e, act μ M k' F x⟫_ℂ)
    {x : Mat n} (hx : x ∈ GLs n) : gel s m A x = (c' / c) • A x := by sorry
