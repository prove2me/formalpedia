-- Prove2me | Theorems.hex_92.hex_90.Thm_GlobalTheory_CompanionTheory_RestT_exists_isRestrTensor
-- name    : GlobalTheory.CompanionTheory.RestT.exists_isRestrTensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:23:46.907188+00:00
-- url     : https://prove2.me/theorems/9290c0c8-3fdf-538a-bedb-61ee99f1bcca
-- title:
--   Rest T: exists is Restr Tensor
-- statement:
--   The Rest T construction uses the exists is Restr Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L229-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsFixedOfFinset.lean#L229-L293

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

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
include hc

theorem GlobalTheory.CompanionTheory.RestT.exists_isRestrTensor [CompleteSpace H] (hπ : IsTopIrreducible π) (hξ : ∀ i, ‖ξ i‖ = 1) (hw1 : ‖w‖ = 1)
    (hw : ∀ i, a i (ξ i) w = w)
    (hadj : ∀ i y y', ContinuousLinearMap.adjoint (a i y') * a i y = ⟪y', y⟫_ℂ • a i (ξ i))
    (hpe : ∀ i x, p i (e i x) = x) (hpe' : ∀ i j, i ≠ j → ∀ x, p j (e i x) = 1)
    (hcomm : ∀ v g, p v g = 1 → ∀ y, Commute (π g) (a v y))
    (hrep : ∀ i x y, π (e i x) * a i y = a i (δ i x y))
    (hk : ∀ g, ∃ s₀ : Finset ι, (∀ i ∉ s₀, δ i (p i g) (ξ i) = ξ i) ∧ ∀ s, s₀ ⊆ s → ∀ k, (∀ i ∈ s, p i k = 1) →
      (∀ i ∉ s, p i k = p i g) → π k w = w) :
    ∃ B, IsRestrTensor p δ ξ π B := by sorry
