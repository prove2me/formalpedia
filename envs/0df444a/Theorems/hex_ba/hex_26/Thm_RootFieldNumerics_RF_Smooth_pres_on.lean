-- Prove2me | Theorems.hex_ba.hex_26.Thm_RootFieldNumerics_RF_Smooth_pres_on
-- name    : RootFieldNumerics.RF.Smooth.pres_on
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:18:22.626872+00:00
-- url     : https://prove2.me/theorems/ba263343-3a65-5b2c-9276-4e1c64177cdc
-- title:
--   Smooth: pres on
-- statement:
--   The Smooth construction uses the pres on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/UnitAtOfSpan.lean#L57-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/UnitAtOfSpan.lean#L57-L126

import Definitions.hex_02.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_FibSandwich
import Definitions.hex_ba.hex_ba.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsUnitMetric
import Definitions.hex_e7.hex_08.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsPoint
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_48.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PointOverNumberFieldValue
import Definitions.hex_2c.hex_7f.Def_Development_WeilBound_CoreStatements_FlagImmersions_UnitAtOfSpan
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
  GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
open RootFieldNumerics RootFieldNumerics.RF
open RootFieldNumerics.RF.Smooth
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}

theorem RootFieldNumerics.RF.Smooth.pres_on (hT : CoordTie ℤ ξ fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) {L : Lat ξ Ω} {a : K → ℤ} {e₀ c₀ : Ω}
    (hD : L.IsDegOn Set.univ y a e₀) (hg : ∀ p ∈ genFibre ℤ ξ, L.IsGenAt p (c₀ * e₀))
    {w : (Σ k, J k) → ℂ} (hw : w ∈ mcPts (mCoordIdeal y)) :
    ∃ g h dg dh, Pres y a c₀ g h dg dh ∧ evC w g ≠ 0 ∧ evC w h ≠ 0 := by sorry
