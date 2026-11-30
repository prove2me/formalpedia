-- Prove2me | Theorems.hex_88.hex_12.Thm_GlobalTheory_ResSel_SpanOddPf_span_abstract
-- name    : GlobalTheory.ResSel.SpanOddPf.span_abstract
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:36:10.579824+00:00
-- url     : https://prove2.me/theorems/8812172b-4826-589a-a144-9902c18252da
-- title:
--   Span Odd Pf: span abstract
-- statement:
--   The Span Odd Pf construction uses the span abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleFormsSpanOddResidueChar.lean#L96-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleFormsSpanOddResidueChar.lean#L96-L174

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_cc.hex_27.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_SkolemNoether
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnramifiedNoJump
import Definitions.hex_c0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleFormsSpanOddResidueChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.SpanOddPf
open Matrix
variable {G K : Type} [Group G] [Field K] {r : ℕ}

theorem GlobalTheory.ResSel.SpanOddPf.span_abstract (ρ₁ ρ₂ : G →* Matrix (Fin r) (Fin r) K) (σ : G →* G) (L : Subgroup G) [hn : L.Normal] (z : G) (d e : K)
    (hσ : ∀ h ∈ L, σ h ∈ L) (hL₁ : ∀ h ∈ L, ρ₁ h = 1) (hL₂ : ∀ h ∈ L, ρ₂ h = 1)
    (hde : d ≠ e) (z₁ : ρ₁ z = d • (1 : Matrix (Fin r) (Fin r) K)) (z₂ : ρ₂ z = e • (1 : Matrix (Fin r) (Fin r) K))
    (z₃ : ρ₂ (σ z) = d • (1 : Matrix (Fin r) (Fin r) K)) (z₄ : ρ₁ (σ z) = e • (1 : Matrix (Fin r) (Fin r) K))
    (h₁ : Submodule.span K (Set.range ρ₁) = ⊤) (h₂ : Submodule.span K (Set.range (ρ₂.comp σ)) = ⊤)
    (hd : ¬ ∃ A : Matrix (Fin r) (Fin r) K, IsUnit A ∧ ∀ g, ρ₂ (σ g) * A = A * ρ₁ g) {n n' : ℕ} (x : Fin n → G → Fin r → K) (y : Fin n' → G → Fin r → K)
    (hx : ∀ a g h, x a (g * h) = x a g + ρ₁ g *ᵥ x a h) (hy : ∀ a g h, y a (g * h) = y a g + ρ₂ g *ᵥ y a h)
    (ix : ∀ u : Fin n → K, (∀ h ∈ L, ∑ a, u a • x a h = 0) → u = 0)
    (iy : ∀ u : Fin n' → K, (∀ h ∈ L, ∑ a, u a • y a h = 0) → u = 0) (c : Fin n → Fin n' → K)
    (hc : ∀ h ∈ L, ∑ a, ∑ b, c a b * (x a h ⬝ᵥ y b h - x a (σ h) ⬝ᵥ y b (σ h)) = 0) : c = 0 := by sorry
