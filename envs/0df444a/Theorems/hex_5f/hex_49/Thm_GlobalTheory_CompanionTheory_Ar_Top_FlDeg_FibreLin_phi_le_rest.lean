-- Prove2me | Theorems.hex_5f.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_phi_le_rest
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.phi_le_rest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:12:14.492473+00:00
-- url     : https://prove2.me/theorems/5f493e6c-f993-579b-ba60-4cae60a70dc3
-- title:
--   Fibre Lin: phi le rest
-- statement:
--   The Fibre Lin construction uses the phi le rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericFibreLinearEquations.lean#L273-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericFibreLinearEquations.lean#L273-L277

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Top.FlDeg
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (K : Type)
variable {Ψ N K}
omit [Fintype Ψ]

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.phi_le_rest (j : K → FlBlock Ψ N) (hj : IsChain j) {k₀ : K} (htop : ∀ k, ((j k).2 : ℕ) ≤ (j k₀).2) :
    PhiF j k₀ ≤ restF j k₀ := by sorry
