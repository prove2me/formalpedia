-- Prove2me | Theorems.hex_d7.hex_72.Thm_Formalism_L2_KerInert_ie_homL_pull
-- name    : Formalism.L2.KerInert.ie_homL_pull
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:43:29.486525+00:00
-- url     : https://prove2.me/theorems/d7725ca5-7001-5d75-993b-8d34bff976c3
-- title:
--   Ker Inert: ie hom L pull
-- statement:
--   The Ker Inert construction uses the ie hom L pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L120-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L120-L134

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
variable {D : D7}
variable {N N' : ℕ}

theorem Formalism.L2.KerInert.ie_homL_pull (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E)
    (h1' : (letI := D.host.cmStar; star γ' * γ') = 1) {M : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {M' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} {A : Matrix (Fin N') (Fin N) D.host.E}
    (hA : A ∈ homL D (SDLat.smulLat γ M) (SDLat.smulLat γ' M')) :
    (letI := D.host.cmStar; star γ' * A * γ) ∈ homL D M M' := by sorry
