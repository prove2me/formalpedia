-- Prove2me | Theorems.hex_9f.hex_59.Thm_GlobalTheory_CompanionTheory_FcSmooth_isSec_comb
-- name    : GlobalTheory.CompanionTheory.FcSmooth.isSec_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:16:00.014614+00:00
-- url     : https://prove2.me/theorems/9f599127-01d8-588b-bf1f-200775563d2d
-- title:
--   Fc Smooth: is Sec comb
-- statement:
--   The Fc Smooth construction uses the is Sec comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothOperatorFacts.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothOperatorFacts.lean#L26-L29

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusJointCurve
import Definitions.hex_df.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevOperatorFacts
import Definitions.hex_f5.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lap
import Definitions.hex_ba.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSpaceCompleteStatement
import Definitions.hex_aa.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightWordLaplacianPowerBoundStatement
import Definitions.hex_8b.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianCasimirRelationStatement
import Definitions.hex_b6.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianPowerCasimirBoundStatement
import Definitions.hex_78.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusOnSobolevStatement
import Definitions.hex_fd.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothOperatorFacts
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
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty ENNReal
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcSmooth
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.FcSmooth.isSec_comb (E : KMod n) (c : ℂ) {f f' : Mat n → E.V} (h : IsSec E f) (h' : IsSec E f') :
    IsSec E (fun y => c • f y + f' y) := by sorry
