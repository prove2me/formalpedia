-- Prove2me | Theorems.hex_73.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_Top_LineUnit_exists_unit
-- name    : GlobalTheory.CompanionTheory.Ar.Top.LineUnit.exists_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:01:05.709673+00:00
-- url     : https://prove2.me/theorems/735db9aa-7caf-5b03-b52f-7795cd68deca
-- title:
--   Line Unit: exists unit
-- statement:
--   The Line Unit construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootOriginHeightComparisonTwo.lean#L101-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootOriginHeightComparisonTwo.lean#L101-L123

import Mathlib
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_0f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArMonoReline
import Definitions.hex_5b.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootOriginHeightComparisonTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.LineUnit
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
  {y : (Σ k, J k) → Ω} {n : Type} {w₀ w₁ : n → Σ k, J k} {a₀ a₁ : K}

theorem GlobalTheory.CompanionTheory.Ar.Top.LineUnit.exists_unit [DecidableEq K] (b₀ : ∀ i, (w₀ i).1 = a₀) (b₁ : ∀ i, (w₁ i).1 = a₁)
    (s₀ : ∀ q : Σ k, J k, q.1 = a₀ → ∃ i, w₀ i = q) (s₁ : ∀ q : Σ k, J k, q.1 = a₁ → ∃ i, w₁ i = q)
    (hw : ∀ i, y (w₀ i) = y (w₁ i)) (a : n) {W : Ideal (MRing J)} (hW : W.IsPrime)
    (hPW : mCoordIdeal y ≤ W) (hrel : GroundTheory.Heights₂.Heights.NumbersDVR.IsRelevant W) :
    ∃ u v : MRing J, u ∉ W ∧ v ∉ W ∧ u * X (w₀ a) - v * X (w₁ a) ∈ mCoordIdeal y := by sorry
