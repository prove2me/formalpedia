-- Prove2me | Theorems.hex_b4.hex_7e.Thm_GlobalTheory_ResSel_SpanOddPf_coeff_eq_zero
-- name    : GlobalTheory.ResSel.SpanOddPf.coeff_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:38:51.004913+00:00
-- url     : https://prove2.me/theorems/b47efc65-2b11-5bd0-a60f-ec76a784bc4a
-- title:
--   Span Odd Pf: coeff eq zero
-- statement:
--   The Span Odd Pf construction uses the coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleFormsSpanOddResidueChar.lean#L25-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CocycleFormsSpanOddResidueChar.lean#L25-L73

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

theorem GlobalTheory.ResSel.SpanOddPf.coeff_eq_zero (ρ₁ ρ₂ : G →* Matrix (Fin r) (Fin r) K) (h₁ : Submodule.span K (Set.range ρ₁) = ⊤)
    (h₂ : Submodule.span K (Set.range ρ₂) = ⊤)
    (hd : ¬ ∃ A : Matrix (Fin r) (Fin r) K, IsUnit A ∧ ∀ g, ρ₂ g * A = A * ρ₁ g)
    (f₁ f₂ : Matrix (Fin r) (Fin r) K →ₗ[K] K) (hf : ∀ g, f₁ (ρ₁ g) = f₂ (ρ₂ g)) : f₁ = 0 := by sorry
