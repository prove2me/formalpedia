-- Prove2me | Theorems.hex_b0.hex_08.Thm_Formalism_L2_KerInert_ie_tPull_smul
-- name    : Formalism.L2.KerInert.ie_tPull_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:14:36.236246+00:00
-- url     : https://prove2.me/theorems/b0089db7-5801-5855-8b77-198606d73d1c
-- title:
--   Ker Inert: ie t Pull smul
-- statement:
--   The Ker Inert construction uses the ie t Pull smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L160-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntEasy.lean#L160-L166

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

theorem Formalism.L2.KerInert.ie_tPull_smul (γ : Matrix (Fin N) (Fin N) D.host.E) (γ' : Matrix (Fin N') (Fin N') D.host.E) (c : ℂ)
    (x : VC D N N') : tPull D (tor0 D cc δ) γ γ' (c • x) = c • tPull D (tor0 D cc δ) γ γ' x := by sorry
