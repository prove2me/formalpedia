-- Prove2me | Theorems.hex_7b.hex_ac.Thm_Formalism_L2_KerInert_ie_La_scale
-- name    : Formalism.L2.KerInert.ie_La_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:42:52.653907+00:00
-- url     : https://prove2.me/theorems/7baca999-942c-5b37-9368-9c186cff55a3
-- title:
--   Ker Inert: ie La scale
-- statement:
--   The Ker Inert construction uses the ie La scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L254-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L254-L264

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.KerInert.ie_La_scale (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {M₁ M₂ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {M₁' M₂' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} (s s' : ℕ)
    (h1 : ∀ x ∈ M₂, (s : D.host.E) • x ∈ M₁) (h2 : ∀ y ∈ M₁', (s' : D.host.E) • y ∈ M₂') :
    La D (tor0 D cc δ) M₁ M₁' ≤
      (La D (tor0 D cc δ) M₂ M₂').comap (DistribMulAction.toAddMonoidHom (VC D N N') (s * s')) := by sorry
