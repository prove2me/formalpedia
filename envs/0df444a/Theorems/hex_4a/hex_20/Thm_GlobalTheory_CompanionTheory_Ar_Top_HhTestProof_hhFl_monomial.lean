-- Prove2me | Theorems.hex_4a.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_hhFl_monomial
-- name    : GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.hhFl_monomial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:05:12.965537+00:00
-- url     : https://prove2.me/theorems/4a209dbc-e1b7-592f-9490-45180b3dd5eb
-- title:
--   Hh Test Proof: hh Fl monomial
-- statement:
--   The Hh Test Proof construction uses the hh Fl monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagHeightTestBound.lean#L116-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagHeightTestBound.lean#L116-L120

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_b4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPowerSumOneZeroStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_ea.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBound
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_2e.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhModel_hhFl_monomial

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

theorem GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.hhFl_monomial (II : IntersectionSystem) (m : Ψ × Fin N →₀ ℕ) (c : ℝ) :
    hhFl Ψ N II (monomial m c) = c * ((-1) ^ m.degree * GroundTheory.Heights₂.Heights.LowerBoundFree.hFlMono Ψ N II m) := by sorry
