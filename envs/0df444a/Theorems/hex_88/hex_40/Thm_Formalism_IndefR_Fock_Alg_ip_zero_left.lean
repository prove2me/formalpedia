-- Prove2me | Theorems.hex_88.hex_40.Thm_Formalism_IndefR_Fock_Alg_ip_zero_left
-- name    : Formalism.IndefR.Fock.Alg.ip_zero_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:43:55.094829+00:00
-- url     : https://prove2.me/theorems/88407f56-e211-5e46-b098-39dbc8d02caf
-- title:
--   Alg: ip zero left
-- statement:
--   The Alg construction uses the ip zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L184-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L184-L187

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

theorem Formalism.IndefR.Fock.Alg.ip_zero_left (hs : IsSesq Sm ip) (h0 : (0 : X → ℂ) ∈ Sm) {f : X → ℂ} (hf : f ∈ Sm) : ip 0 f = 0 := by sorry
