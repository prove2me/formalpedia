-- Prove2me | Theorems.hex_7b.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_indep_uF
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.indep_uF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:12:14.230138+00:00
-- url     : https://prove2.me/theorems/7be1cc18-0ccc-5799-8bf5-2eab7dcb4a78
-- title:
--   Fibre Lin: indep u F
-- statement:
--   The Fibre Lin construction uses the indep u F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericFibreLinearEquations.lean#L319-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericFibreLinearEquations.lean#L319-L322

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
omit [Fintype Ψ] [DecidableEq Ψ]

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.indep_uF (j : K → FlBlock Ψ N) (k₀ : K) (hle : PhiF j k₀ ≤ restF j k₀) (w : CF Ψ N K) (hw0 : w ≠ 0)
    (hw : w ∈ restF j k₀) : AlgebraicIndependent (PhiF j k₀) (uF j k₀ w) := by sorry
