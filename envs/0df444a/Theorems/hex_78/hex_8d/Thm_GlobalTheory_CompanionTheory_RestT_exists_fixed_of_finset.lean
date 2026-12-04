-- Prove2me | Theorems.hex_78.hex_8d.Thm_GlobalTheory_CompanionTheory_RestT_exists_fixed_of_finset
-- name    : GlobalTheory.CompanionTheory.RestT.exists_fixed_of_finset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:23:37.580636+00:00
-- url     : https://prove2.me/theorems/788daa81-5608-5fed-adba-421f83e00fd6
-- title:
--   Rest T: exists fixed of finset
-- statement:
--   The Rest T construction uses the exists fixed of finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L302-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L302-L325

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RestT
variable {ι H : Type} {X : ι → Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [∀ i, NormedAddCommGroup (X i)] [∀ i, InnerProductSpace ℂ (X i)]

theorem GlobalTheory.CompanionTheory.RestT.exists_fixed_of_finset [DecidableEq ι] {A : ∀ i, X i → X i → (H →L[ℂ] H)}
    (hc : ∀ i j, i ≠ j → ∀ y ξ y' ξ', Commute (A i y ξ) (A j y' ξ'))
    (hsel : ∀ i (w : H), w ≠ 0 → ∃ ξ, ‖ξ‖ = 1 ∧ A i ξ ξ w ≠ 0)
    (hproj : ∀ i ξ, ‖ξ‖ = 1 → A i ξ ξ * A i ξ ξ = A i ξ ξ)
    (Inv : H → Prop) (s : Finset ι) (hstep : ∀ i ∈ s, ∀ ξ w, Inv w → Inv (A i ξ ξ w)) {w₀ : H} (h₀ : Inv w₀)
    (hw₀ : w₀ ≠ 0) :
    ∃ (ξ : ∀ i, X i) (w : H), w ≠ 0 ∧ Inv w ∧ ∀ i ∈ s, ‖ξ i‖ = 1 ∧ A i (ξ i) (ξ i) w = w := by sorry
