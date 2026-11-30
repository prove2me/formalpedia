-- Prove2me | Theorems.hex_82.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Giv_vanishesOnChart_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.vanishesOnChart_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:21:16.971717+00:00
-- url     : https://prove2.me/theorems/82f7ba01-9ac0-52f9-be0f-6bf2fb92abe6
-- title:
--   Giv: vanishes On Chart zero
-- statement:
--   The Giv construction uses the vanishes On Chart zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HeightsNonnegOfIntersectionSystem.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HeightsNonnegOfIntersectionSystem.lean#L40-L42

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_4f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionPointHeight
import Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
import Definitions.hex_00.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HeightsNonnegOfIntersectionSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology NumberField
open GroundTheory.Heights₂.Heights.Targets.BoundedSectionTransfer
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Giv.vanishesOnChart_zero (W : Ideal (MRing ι)) (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) :
    VanishesOnChart W y c 0 := by sorry
