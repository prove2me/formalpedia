-- Prove2me | Theorems.hex_90.hex_8f.Thm_PositivityTheory_Rg_BcB_CG_mult_equivariant_val
-- name    : PositivityTheory.Rg.BcB.CG.mult_equivariant_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:20:28.710788+00:00
-- url     : https://prove2.me/theorems/908fc3da-5ba9-53ce-a318-f2cf13d6a4c0
-- title:
--   CG: mult equivariant val
-- statement:
--   The CG construction uses the mult equivariant val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/MultHasCompactSupport.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/MultHasCompactSupport.lean#L63-L65

import Definitions.hex_ee.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntZero
import Definitions.hex_12.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevelStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {n : ℕ}
variable [MeasurableSpace (G n)] {μ : Measure (G n)} {M : KMod n} {k : Mat n → (M.V →L[ℂ] M.V)}
  {val : Inf n → ℂ} {T : ℝ}

theorem PositivityTheory.Rg.BcB.CG.mult_equivariant_val (h : IsMult μ M k val T) (y : G n) (u₁ u₂ : Matrix.unitaryGroup (Fin n) ℂ) :
    k (u₁.1 * y.val * u₂.1) = M.ρ u₁ * k y.val * M.ρ u₂ := by sorry
