-- Prove2me | Theorems.hex_61.hex_fd.Thm_Formalism_L2_KerInert_ie_embV_nsmul
-- name    : Formalism.L2.KerInert.ie_embV_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:43:15.995595+00:00
-- url     : https://prove2.me/theorems/61fd397a-d3a6-5a4e-9b03-94912629316a
-- title:
--   Ker Inert: ie emb V nsmul
-- statement:
--   The Ker Inert construction uses the ie emb V nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L248-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L248-L252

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

theorem Formalism.L2.KerInert.ie_embV_nsmul (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (k : ℕ) (A : Matrix (Fin N') (Fin N) D.host.E) :
    k • embV D (tor0 D cc δ) A = embV D (tor0 D cc δ) (((k : ℕ) : D.host.E) • A) := by sorry
