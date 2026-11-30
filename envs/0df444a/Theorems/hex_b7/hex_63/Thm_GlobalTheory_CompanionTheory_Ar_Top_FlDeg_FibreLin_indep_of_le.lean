-- Prove2me | Theorems.hex_b7.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_indep_of_le
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.indep_of_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:12:16.102594+00:00
-- url     : https://prove2.me/theorems/b763e00f-c11c-568c-b344-287777f7ff80
-- title:
--   Fibre Lin: indep of le
-- statement:
--   The Fibre Lin construction uses the indep of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericFibreLinearEquations.lean#L134-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericFibreLinearEquations.lean#L134-L141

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

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.indep_of_le {F E D : Type} [Field F] [Field E] [Algebra F E] (A B : IntermediateField F E) (hle : A ≤ B)
    (y : Option D → E) (hy : AlgebraicIndependent B y) (w : E) (hw0 : w ≠ 0) (hw : w ∈ B) :
    AlgebraicIndependent A (fun c => y (some c) * y none * w⁻¹) := by sorry
