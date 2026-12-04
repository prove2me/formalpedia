-- Prove2me | Theorems.hex_a1.hex_fa.Thm_GlobalTheory_CompanionTheory_RestT_IsOpFam_exists_ne_zero
-- name    : GlobalTheory.CompanionTheory.RestT.IsOpFam.exists_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:21:41.135622+00:00
-- url     : https://prove2.me/theorems/a1fa07e4-f449-5c20-a5f7-6971ccde7d5d
-- title:
--   Is Op Fam: exists ne zero
-- statement:
--   The Is Op Fam construction uses the exists ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L77-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L77-L98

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

theorem GlobalTheory.CompanionTheory.RestT.IsOpFam.exists_ne_zero [CompleteSpace H] (hA : IsOpFam δ ρ A) (hi : IsIsotypic δ ρ) (hδ : IsIrrUnitary δ)
    (hρ : IsUnitaryRep ρ) {w : H} (hw : w ≠ 0) : ∃ ξ : X, ‖ξ‖ = 1 ∧ A ξ ξ w ≠ 0 := by sorry
