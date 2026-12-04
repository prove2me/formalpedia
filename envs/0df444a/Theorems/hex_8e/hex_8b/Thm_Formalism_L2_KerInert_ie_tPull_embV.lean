-- Prove2me | Theorems.hex_8e.hex_8b.Thm_Formalism_L2_KerInert_ie_tPull_embV
-- name    : Formalism.L2.KerInert.ie_tPull_embV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:39:51.153527+00:00
-- url     : https://prove2.me/theorems/8e8b0db9-e993-53a1-86c3-8ddeec105b26
-- title:
--   Ker Inert: ie t Pull emb V
-- statement:
--   The Ker Inert construction uses the ie t Pull emb V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L172-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L172-L185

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
variable (cc : Ideal (𝓞 D.host.K)) (δ : ℂ)

theorem Formalism.L2.KerInert.ie_tPull_embV (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E)
    (A : Matrix (Fin N') (Fin N) D.host.E) :
    tPull D (tor0 D cc δ) γ γ' (embV D (tor0 D cc δ) A) =
      embV D (tor0 D cc δ) (letI := D.host.cmStar; star γ' * A * γ) := by sorry
