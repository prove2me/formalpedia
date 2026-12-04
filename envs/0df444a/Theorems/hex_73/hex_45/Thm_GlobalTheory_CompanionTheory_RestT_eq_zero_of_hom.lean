-- Prove2me | Theorems.hex_73.hex_45.Thm_GlobalTheory_CompanionTheory_RestT_eq_zero_of_hom
-- name    : GlobalTheory.CompanionTheory.RestT.eq_zero_of_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:23:49.796092+00:00
-- url     : https://prove2.me/theorems/73457e18-069f-5a5b-bc70-84c8b3596d48
-- title:
--   Rest T: eq zero of hom
-- statement:
--   The Rest T construction uses the eq zero of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L30-L36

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

theorem GlobalTheory.CompanionTheory.RestT.eq_zero_of_hom [CompleteSpace H] (hi : IsIsotypic δ ρ) {v : H}
    (h : ∀ T ∈ homIn δ ρ ⊤, ∀ x, ⟪T x, v⟫_ℂ = 0) : v = 0 := by sorry
