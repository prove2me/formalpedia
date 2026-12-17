-- Prove2me | Theorems.hex_6c.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RootNef_nefOnFibres_of_wt
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.RootNef.nefOnFibres_of_wt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:27:10.834079+00:00
-- url     : https://prove2.me/theorems/6ca78cd6-a481-5455-a21a-4b6d7f0bf727
-- title:
--   Root Nef: nef On Fibres of wt
-- statement:
--   The Root Nef construction uses the nef On Fibres of wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NefOnFibresBlockXdegSumsOfRootLines.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NefOnFibresBlockXdegSumsOfRootLines.lean#L25-L40

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_98.hex_01.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExists
import Definitions.hex_11.hex_0d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagStatement
import Definitions.hex_6a.hex_91.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagHodgeStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_e3.hex_63.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_GeoNumOneLin
import Definitions.hex_18.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesWeightBoundOfFreeStatement
import Definitions.hex_b1.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptGlobalNefBoundStatement
import Definitions.hex_21.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NefOnFibresBlockXdegSumsOfRootLines
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.RootNef

theorem GlobalTheory.CompanionTheory.Ar.Cusp.RootNef.nefOnFibres_of_wt {Ψ : Type} [Fintype Ψ] {N : ℕ} (M : Top.RootModel Ψ N) (n : Ψ × Fin N → ℤ)
    (h : ∀ p : ℕ, p.Prime → M.NefAt p (fun τ i => -(n (τ, i) : ℝ)) 0) :
    NefOnFibres (mCoordIdeal M.y) (∑ r, n r • M.xdeg r) := by sorry
