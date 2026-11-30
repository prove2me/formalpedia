-- Prove2me | Theorems.hex_94.hex_27.Thm_Formalism_IndefR_Fock_Alg_ip_zero_right
-- name    : Formalism.IndefR.Fock.Alg.ip_zero_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:44:00.889108+00:00
-- url     : https://prove2.me/theorems/942754a7-bd0b-533d-b8f2-5e3b2249d794
-- title:
--   Alg: ip zero right
-- statement:
--   The Alg construction uses the ip zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L189-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L189-L192

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
  {ip : (X → ℂ) → (X → ℂ) → ℂ}

theorem Formalism.IndefR.Fock.Alg.ip_zero_right (hs : IsSesq Sm ip) (h0 : (0 : X → ℂ) ∈ Sm) {f : X → ℂ} (hf : f ∈ Sm) : ip f 0 = 0 := by sorry
