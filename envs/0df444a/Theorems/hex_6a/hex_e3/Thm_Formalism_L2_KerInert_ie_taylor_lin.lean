-- Prove2me | Theorems.hex_6a.hex_e3.Thm_Formalism_L2_KerInert_ie_taylor_lin
-- name    : Formalism.L2.KerInert.ie_taylor_lin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:15:10.494503+00:00
-- url     : https://prove2.me/theorems/6ae3291a-7b8a-5553-b9f2-82a0fa066a2a
-- title:
--   Ker Inert: ie taylor lin
-- statement:
--   The Ker Inert construction uses the ie taylor lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L63-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L63-L72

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

theorem Formalism.L2.KerInert.ie_taylor_lin {m : ℕ} (c : Fin m → ℂ) (G : Fin m → VC D N N' → ℂ)
    (hG : ∀ k (n : ℕ), ContDiff ℂ n (G k)) (α : Mono D N N') :
    taylor D (fun z => ∑ k, c k * G k z) α = ∑ k, c k * taylor D (G k) α := by sorry
