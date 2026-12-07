-- Prove2me | Theorems.hex_a0.hex_e4.Thm_GlobalTheory_SWLink_LeviChart_siegel_blocks
-- name    : GlobalTheory.SWLink.LeviChart.siegel_blocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:23:28.822997+00:00
-- url     : https://prove2.me/theorems/a0e45b95-3cb4-597c-b08e-8c7ddcc9eece
-- title:
--   Levi Chart: siegel blocks
-- statement:
--   The Levi Chart construction uses the siegel blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviChartBlockDiagonalAdjoint.lean#L99-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviChartBlockDiagonalAdjoint.lean#L99-L111

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviChartBlockDiagonalAdjoint
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
open GlobalTheory GlobalTheory.SWLink GlobalTheory.SWLink.LeviChart
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model
variable {D : D7} {n : ℕ}
variable {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E} {T : GL (Fin (n + n)) D.host.E} {κ : UD D J₂ ≃* G D n}
  {J : Matrix (Fin n) (Fin n) D.host.E}

theorem GlobalTheory.SWLink.LeviChart.siegel_blocks (hκ : IsChartW T κ) (hT : IsWittBasis D.sp.cm.sig J 1 T) {g : UD D J₂}
    (hk : KeepsDiag finSumFinEquiv (umat g)) : ∃ b d : Mx D n n,
      mat (κ g) = blk4 (leviMat finSumFinEquiv (umat g)) b 0 d ∧ adj (leviMat finSumFinEquiv (umat g)) * d = 1 ∧
      ((∀ w ∈ antiSub (AE D) finSumFinEquiv, umat g *ᵥ w ∈ antiSub (AE D) finSumFinEquiv) → b = 0) := by sorry
