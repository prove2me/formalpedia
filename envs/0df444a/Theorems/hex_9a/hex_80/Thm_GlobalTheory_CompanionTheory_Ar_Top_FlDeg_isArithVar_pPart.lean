-- Prove2me | Theorems.hex_9a.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_isArithVar_pPart
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.isArithVar_pPart
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:00:49.935772+00:00
-- url     : https://prove2.me/theorems/9a802503-32ab-5668-b698-e4d29be00ec1
-- title:
--   Fl Deg: is Arith Var p Part
-- statement:
--   The Fl Deg construction uses the is Arith Var p Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagChainArithVariety.lean#L128-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagChainArithVariety.lean#L128-L177

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_00.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagArithVar
import Definitions.hex_30.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_Assembly
import Definitions.hex_46.hex_09.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagChainArithVariety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg GroundTheory.Heights₂.Heights.LowerBoundFree.FlagArithVar
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} {K : Type}

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.isArithVar_pPart (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (K : Type) [Fintype K] [Nonempty K]
    (j : K → FlBlock Ψ N) (hj : IsChain j) : IsArithVar (PPart j) (cellDim j + 1) := by sorry
