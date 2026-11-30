-- Prove2me | Theorems.hex_94.hex_a4.Thm_CoverDenseAlt_HtF_coordIdeal_eq
-- name    : CoverDenseAlt.HtF.coordIdeal_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:44:33.941277+00:00
-- url     : https://prove2.me/theorems/94a4cc07-9e7f-5fd5-a5b1-b4754f495baf
-- title:
--   Ht F: coord Ideal eq
-- statement:
--   The Ht F construction uses the coord Ideal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/IntersectionNumberEqLineHeight.lean#L86-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/IntersectionNumberEqLineHeight.lean#L86-L103

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
import Definitions.hex_14.hex_81.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IntersectionNumberEqLineHeight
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
open CoverDenseAlt CoverDenseAlt.HtF
open CoverDenseAlt.Rename₂
open GroundTheory.Heights₂.Heights (blockIdx flatCone unflatCone Cone BlockNonzero orbitIdeal coordField coordVec height
  blockNonzero_unflatCone_iff chartMonomial)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable [DecidableEq K] {n : K → ℕ} (e : ∀ k, ι k ≃ blockIdx n k)
omit [DecidableEq K]

theorem CoverDenseAlt.HtF.coordIdeal_eq (x : Cone n (AlgebraicClosure ℚ)) (f : MRing ι) :
    f ∈ mCoordIdeal (pull e (flatCone (coordVec x))) ↔ ren e f ∈ orbitIdeal x := by sorry
