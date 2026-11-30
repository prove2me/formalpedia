-- Prove2me | Theorems.hex_a2.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_Br_fix_restrict
-- name    : Formalism.L2.GlobalTheoryTheory.Br.fix_restrict
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:33:44.616389+00:00
-- url     : https://prove2.me/theorems/a2be4962-2c80-4376-82ec-3f5826f045c3
-- title:
--   Br: fix restrict
-- statement:
--   The Br construction uses the fix restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FixOrthogonalVector.lean#L124-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FixOrthogonalVector.lean#L124-L155

import Definitions.hex_ce.hex_96.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LengthInverseBound
import Definitions.hex_9b.hex_10.Def_Formalism_LocalToGlobal_HermitianForms_PrkSmul
import Definitions.hex_2a.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FixOrthogonalVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open NumberField Formalism.UG Matrix
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.GlobalTheoryTheory.Br.fix_restrict {N N' : ℕ} (σ : E →+* E) (J : Matrix (Fin N) (Fin N) E) (J' : Matrix (Fin N') (Fin N') E)
    (ι : (Fin N' → E) →ₗ[E] (Fin N → E)) (hinj : Function.Injective ι) (z0 : Fin N → E)
    (hiso : ∀ x x', hform σ J (ι x) (ι x') = hform σ J' x x')
    (horth : ∀ x, hform σ J (ι x) z0 = 0 ∧ hform σ J z0 (ι x) = 0)
    (hspan : ∀ y, ∃ (x : Fin N' → E) (s : E), y = ι x + s • z0)
    (hzz : hform σ J z0 z0 ≠ 0)
    (γ : Matrix (Fin N) (Fin N) E) (hγ : ∀ x y, hform σ J (γ *ᵥ x) (γ *ᵥ y) = hform σ J x y) (hfix : γ *ᵥ z0 = z0) :
    ∃ δ : Matrix (Fin N') (Fin N') E, (∀ x, γ *ᵥ ι x = ι (δ *ᵥ x)) ∧
      ∀ x y, hform σ J' (δ *ᵥ x) (δ *ᵥ y) = hform σ J' x y := by sorry
