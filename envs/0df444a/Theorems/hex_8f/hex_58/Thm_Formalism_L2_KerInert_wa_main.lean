-- Prove2me | Theorems.hex_8f.hex_58.Thm_Formalism_L2_KerInert_wa_main
-- name    : Formalism.L2.KerInert.wa_main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:14:56.478756+00:00
-- url     : https://prove2.me/theorems/8f5822e8-638a-52d7-a5cd-edefce2f9ffd
-- title:
--   Ker Inert: wa main
-- statement:
--   The Ker Inert construction uses the wa main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L171-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntWeak.lean#L171-L262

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

theorem Formalism.L2.KerInert.wa_main (hWA : WAPlaces) (hCM : PI.UG.IsCMUnram E) (p : ℕ) (hp : p.Prime) (n : ℕ)
    (L : Submodule (𝓞 E) (Fin n → E)) (hL : Formalism.BasicNotions.IsSDLat E n L) :
    ∃ (γ : Matrix.unitaryGroup (Fin n) E) (M : Submodule (𝓞 E) (Fin n → E)),
      Formalism.BasicNotions.IsSDLat E n M ∧
      (∃ s : ℕ, Nat.Coprime s p ∧ (∀ x ∈ PI.UG.stdLat E n, (s : E) • x ∈ M) ∧
        ∀ x ∈ M, (s : E) • x ∈ PI.UG.stdLat E n) ∧
      L = Formalism.BasicNotions.SDLat.smulLat (γ : Matrix (Fin n) (Fin n) E) M := by sorry
