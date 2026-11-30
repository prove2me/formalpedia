-- Prove2me | Theorems.hex_53.hex_d6.Thm_SheetDecomposition_ChartForm_exists_point
-- name    : SheetDecomposition.ChartForm.exists_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:44.93642+00:00
-- url     : https://prove2.me/theorems/53d6bed8-ad42-5200-a69b-dc1ed2ae219f
-- title:
--   Chart Form: exists point
-- statement:
--   The Chart Form construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ChartMeetsPoint.lean#L115-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ChartMeetsPoint.lean#L115-L119

import Definitions.hex_e0.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsForm
import Definitions.hex_e7.hex_08.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.ChartForm
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
set_option maxHeartbeats 2000000

theorem SheetDecomposition.ChartForm.exists_point {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}
    (T : CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩))
    (w : (Σ k, J k) → ℂ) (hu : ∀ k, ∃ c, IsUnit (w ⟨k, c⟩)) (hk : ∀ g ∈ mCoordIdeal y, aeval w g = 0) :
    ∃ z : Spec (CommRingCat.of ℂ) ⟶ X, genPt ξ ⤳ centre z ∧ CoordsAt ξ y z w := by sorry
