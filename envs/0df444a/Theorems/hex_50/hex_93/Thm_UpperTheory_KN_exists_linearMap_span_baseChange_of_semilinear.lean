-- Prove2me | Theorems.hex_50.hex_93.Thm_UpperTheory_KN_exists_linearMap_span_baseChange_of_semilinear
-- name    : UpperTheory.KN.exists_linearMap_span_baseChange_of_semilinear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:02.766756+00:00
-- url     : https://prove2.me/theorems/50931f57-b63b-5977-8ef9-663524506d85
-- title:
--   KN: exists linear Map span base Change of semilinear
-- statement:
--   The KN construction uses the exists linear Map span base Change of semilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsLinearMapSpanBaseChangeOfSemilinear.lean#L3-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/DeRhamLattices/ExistsLinearMapSpanBaseChangeOfSemilinear.lean#L3-L71

import Mathlib
import Definitions.hex_1f.hex_36.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsLinearMapSpanBaseChangeOfSemilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.KN.exists_linearMap_span_baseChange_of_semilinear :
    ∀ {O O' LL Q : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CommRing O'] [Field LL] [Algebra O' LL]
      [AddCommGroup Q] [Module O' Q] (f : O →+* O') (fK : FractionRing O →+* LL) {a n : ℕ}
      (Y : Submodule O (Fin a → Fin n → FractionRing O)) (ψ : ↥Y →+ Q),
      Function.Injective (algebraMap O' LL) → (∀ c, fK (algebraMap O (FractionRing O) c) = algebraMap O' LL (f c)) → Y.FG →
      (∀ (c : O) (y : ↥Y), ψ (c • y) = f c • ψ y) →
      ∃ φ : ↥(Submodule.span O' ((fun (y : Fin a → Fin n → FractionRing O) j m => fK (y j m)) '' (Y : Set _))) →ₗ[O'] Q,
        ∀ y : ↥Y, φ ⟨fun j m => fK (y.1 j m), Submodule.subset_span ⟨y.1, y.2, rfl⟩⟩ = ψ y := by sorry
