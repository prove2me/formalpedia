-- Prove2me | Theorems.hex_b7.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_xP_mem_span
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.xP_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:12:37.527406+00:00
-- url     : https://prove2.me/theorems/b7b42398-efe8-5140-9185-c3814879475a
-- title:
--   Fibre Lin: x P mem span
-- statement:
--   The Fibre Lin construction uses the x P mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericFibreLinearEquations.lean#L325-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericFibreLinearEquations.lean#L325-L341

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

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.xP_mem_span (j : K → FlBlock Ψ N) (k₀ : K) (w : CF Ψ N K) (hw0 : w ≠ 0)
    (hB : ∀ B : Fin (j k₀).2 → Fin N, StrictMono B →
      thF Ψ N K (minorPolynomial Ψ N (j k₀).1 (j k₀).2 (by have := (j k₀).2.2; omega) B) * w ∈ PhiF j k₀)
    (A : PIdx j k₀) : xP j ⟨k₀, A⟩ ∈ Submodule.span (PhiF j k₀) (Set.range (uF j k₀ w)) := by sorry
