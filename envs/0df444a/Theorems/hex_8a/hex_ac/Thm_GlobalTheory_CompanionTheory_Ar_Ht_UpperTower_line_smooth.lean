-- Prove2me | Theorems.hex_8a.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Ht_UpperTower_line_smooth
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.UpperTower.line_smooth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:31:54.716077+00:00
-- url     : https://prove2.me/theorems/8aacc120-b6f8-5ecc-a437-4e26441a50d9
-- title:
--   Upper Tower: line smooth
-- statement:
--   The Upper Tower construction uses the line smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI6OfReference.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TowerI6OfReference.lean#L68-L70

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_e4.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootHeightDifferenceBoundStatement
import Definitions.hex_b3.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsLiftStatement
import Definitions.hex_c0.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundedHeightPointsDenseStatement
import Definitions.hex_01.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScalingStatement
import Definitions.hex_e7.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NumberFieldPointHeightStatement
import Definitions.hex_8f.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantWeightGapShiftStatement
import Definitions.hex_07.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerI6OfReference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.UpperTower
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Ht.UpperTower.line_smooth (R : RootModel Ψ N) (t : ℝ) : ∀ j, IsSmoothHerm (R.line t j)
  := by sorry
