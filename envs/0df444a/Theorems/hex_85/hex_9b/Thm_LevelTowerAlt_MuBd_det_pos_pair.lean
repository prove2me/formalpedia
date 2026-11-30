-- Prove2me | Theorems.hex_85.hex_9b.Thm_LevelTowerAlt_MuBd_det_pos_pair
-- name    : LevelTowerAlt.MuBd.det_pos_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:26:21.279924+00:00
-- url     : https://prove2.me/theorems/859b9866-ccaf-59ee-b0cc-428d6db8d33f
-- title:
--   Mu Bd: det pos pair
-- statement:
--   The Mu Bd construction uses the det pos pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MuPotentialSmoothOffBoundary.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/MuPotentialSmoothOffBoundary.lean#L66-L69

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_d9.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramAtLocalLog
import Definitions.hex_96.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ContDiffAtSqrtQuotNormSq
import Definitions.hex_20.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeMetricFramePropertiesStatement
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
import Definitions.hex_d4.hex_28.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MuPotentialSmoothOffBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.MuBd
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements Asymptotics
open scoped ComplexOrder
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)

theorem LevelTowerAlt.MuBd.det_pos_pair {j N : ℕ} (hj : j ≤ N) {G : Matrix (Fin N) (Fin N) ℂ} (hG : G.PosDef) :
    0 < G.det.re ∧ 0 < (G.submatrix (headIdx hj) (headIdx hj)).det.re := by sorry
