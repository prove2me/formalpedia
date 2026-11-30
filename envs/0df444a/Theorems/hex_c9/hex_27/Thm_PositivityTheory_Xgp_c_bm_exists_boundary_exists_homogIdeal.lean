-- Prove2me | Theorems.hex_c9.hex_27.Thm_PositivityTheory_Xgp_c_bm_exists_boundary_exists_homogIdeal
-- name    : PositivityTheory.Xgp.c_bm_exists_boundary.exists_homogIdeal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:11:54.599522+00:00
-- url     : https://prove2.me/theorems/c927e8e9-823d-56ab-bd1d-49d162e88f1e
-- title:
--   c bm exists boundary: exists homog Ideal
-- statement:
--   The c bm exists boundary construction uses the exists homog Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LeMCoordIdealOfTorus.lean#L123-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/LeMCoordIdealOfTorus.lean#L123-L200

import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_48.hex_6c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LeMCoordIdealOfTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_boundary

theorem PositivityTheory.Xgp.c_bm_exists_boundary.exists_homogIdeal {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
    [CharZero Ω] (x : (Σ k, J k) → Ω) (n : ℕ) (bd : Ideal (MRing J)) (hs : Cmp.IsSncModel x n bd)
    (ha : IsArithVar (mCoordIdeal x) (n + 1))
    (ht : ∀ z ∈ mcPts (mCoordIdeal x) ∩ mcPts bd, ∀ c : K → ℂ, (∀ k, c k ≠ 0) →
      GroundTheory.Heights₂.Heights.LowerBoundFree.torusSmul c z ∈ mcPts (mCoordIdeal x) ∩ mcPts bd) :
    ∃ I : Ideal (MRing J), IsMultiHomogIdeal I ∧ ¬ I ≤ mCoordIdeal x ∧ Cmp.IsSncModel x n I ∧
      mcPts (mCoordIdeal x) ∩ mcPts I = mcPts (mCoordIdeal x) ∩ mcPts bd := by sorry
