-- Prove2me | Theorems.hex_63.hex_fd.Thm_GlobalTheory_CompanionTheory_RestT_IsOpFam_apply_fixed
-- name    : GlobalTheory.CompanionTheory.RestT.IsOpFam.apply_fixed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:24:04.087925+00:00
-- url     : https://prove2.me/theorems/63fd9e33-02dd-5a0f-a74d-55b9635d90a3
-- title:
--   Is Op Fam: apply fixed
-- statement:
--   The Is Op Fam construction uses the apply fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L111-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L111-L123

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
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {A : X → X → (H →L[ℂ] H)}

theorem GlobalTheory.CompanionTheory.RestT.IsOpFam.apply_fixed [CompleteSpace H] (hA : IsOpFam δ ρ A) (hi : IsIsotypic δ ρ) (hδ : IsIrrUnitary δ)
    (hρ : IsUnitaryRep ρ) (K : Subgroup G) {ξ : X} (hξ : ‖ξ‖ = 1)
    (hl : ∀ x : X, (∀ k ∈ K, δ k x = x) → ∃ c : ℂ, x = c • ξ) {h : H} (hK : ∀ k ∈ K, ρ k h = h) : A ξ ξ h = h := by sorry
