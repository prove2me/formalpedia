-- Prove2me | Theorems.hex_c1.hex_35.Thm_SheetDecomposition_ChartForm_exists_form
-- name    : SheetDecomposition.ChartForm.exists_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:44.968989+00:00
-- url     : https://prove2.me/theorems/c135273f-87ee-4c4d-b85a-1c1c884ad148
-- title:
--   Chart Form: exists form
-- statement:
--   The Chart Form construction uses the exists form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ChartMeetsForm.lean#L16-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/ChartMeetsForm.lean#L16-L101

import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Definitions.hex_e0.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsForm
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

theorem SheetDecomposition.ChartForm.exists_form {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}
    (T : CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩)) (U : X.Opens) (hU : genPt ξ ∈ U) :
    ∃ g : MvPolynomial (Σ k, J k) ℤ, g ∉ mCoordIdeal y ∧ ∀ (z : Spec (CommRingCat.of ℂ) ⟶ X) (w : (Σ k, J k) → ℂ),
      genPt ξ ⤳ centre z → CoordsAt ξ y z w → aeval w g ≠ 0 → centre z ∈ U := by sorry
