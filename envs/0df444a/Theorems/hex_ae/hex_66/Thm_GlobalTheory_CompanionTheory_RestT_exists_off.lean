-- Prove2me | Theorems.hex_ae.hex_66.Thm_GlobalTheory_CompanionTheory_RestT_exists_off
-- name    : GlobalTheory.CompanionTheory.RestT.exists_off
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:23:26.27455+00:00
-- url     : https://prove2.me/theorems/ae668887-45ba-59d4-8c61-76f09dafbd48
-- title:
--   Rest T: exists off
-- statement:
--   The Rest T construction uses the exists off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L204-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L204-L225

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
variable {ι G H : Type} {Γ Hs : ι → Type} [Group G] [∀ i, Group (Γ i)] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [∀ i, NormedAddCommGroup (Hs i)] [∀ i, InnerProductSpace ℂ (Hs i)]
  {a : ∀ i, Hs i → (H →L[ℂ] H)} {ξ : ∀ i, Hs i} {w : H}
variable (hc : ∀ i j, i ≠ j → ∀ y y', Commute (a i y) (a j y'))
variable {p : ∀ i, G →* Γ i} {e : ∀ i, Γ i →* G} {δ : ∀ i, Γ i →* (Hs i →L[ℂ] Hs i)} {π : G →* (H →L[ℂ] H)}

theorem GlobalTheory.CompanionTheory.RestT.exists_off [DecidableEq ι] (hpe : ∀ i x, p i (e i x) = x) (hpe' : ∀ i j, i ≠ j → ∀ x, p j (e i x) = 1)
    (hcomm : ∀ v g, p v g = 1 → ∀ y, Commute (π g) (a v y))
    (hrep : ∀ i x y, π (e i x) * a i y = a i (δ i x y)) (s : Finset ι) (g : G) :
    ∃ k, (∀ i ∈ s, p i k = 1) ∧ (∀ i ∉ s, p i k = p i g) ∧
      ∀ y, π g * pr hc s y = pr hc s (fun i => δ i (p i g) (y i)) * π k := by sorry
