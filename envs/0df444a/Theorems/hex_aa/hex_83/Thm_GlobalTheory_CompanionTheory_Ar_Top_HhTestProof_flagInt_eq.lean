-- Prove2me | Theorems.hex_aa.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_flagInt_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.flagInt_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:05:01.851173+00:00
-- url     : https://prove2.me/theorems/aa839544-1af0-51c6-9bfa-9c756d19b84a
-- title:
--   Hh Test Proof: flag Int eq
-- statement:
--   The Hh Test Proof construction uses the flag Int eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagHeightTestBound.lean#L145-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagHeightTestBound.lean#L145-L164

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_b4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPowerSumOneZeroStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_ea.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.flagInt_eq (G : GroundTheory.Heights₂.Heights.LowerBoundFree.RootPoly Ψ N) :
    ((GroundTheory.Heights₂.Heights.LowerBoundFree.flagInt Ψ N G : ℚ) : ℝ) = flR (map (algebraMap ℚ ℝ) G) := by sorry
