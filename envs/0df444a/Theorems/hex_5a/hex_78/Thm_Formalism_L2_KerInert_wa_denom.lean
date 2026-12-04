-- Prove2me | Theorems.hex_5a.hex_78.Thm_Formalism_L2_KerInert_wa_denom
-- name    : Formalism.L2.KerInert.wa_denom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:40:39.855272+00:00
-- url     : https://prove2.me/theorems/5a782304-d1f3-5980-91af-be8defc70a3f
-- title:
--   Ker Inert: wa denom
-- statement:
--   The Ker Inert construction uses the wa denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L77-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L77-L142

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_9a.hex_a6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnimodGenus
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.KerInert.wa_denom (p : ℕ) (hp : p.Prime) {n : ℕ} (M₁ M₂ : Submodule (𝓞 E) (PI.UG.Sp E n)) (h1 : M₁.FG)
    (h : ∀ P : Ideal (𝓞 E), P.IsMaximal → (p : 𝓞 E) ∈ P → M₁ ≤ PI.UG.loc (K := E) P M₂) :
    ∃ s : ℕ, Nat.Coprime s p ∧ ∀ x ∈ M₁, (s : E) • x ∈ M₂ := by sorry
