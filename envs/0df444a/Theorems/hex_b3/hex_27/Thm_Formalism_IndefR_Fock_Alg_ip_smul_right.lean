-- Prove2me | Theorems.hex_b3.hex_27.Thm_Formalism_IndefR_Fock_Alg_ip_smul_right
-- name    : Formalism.IndefR.Fock.Alg.ip_smul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:45:02.258553+00:00
-- url     : https://prove2.me/theorems/b327d31c-39bf-5e29-9697-cf0a551667b0
-- title:
--   Alg: ip smul right
-- statement:
--   The Alg construction uses the ip smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L199-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L199-L202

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

theorem Formalism.IndefR.Fock.Alg.ip_smul_right (hs : IsSesq Sm ip) (h0 : (0 : X → ℂ) ∈ Sm) (c : ℂ) {g h : X → ℂ} (hg : g ∈ Sm) (hh : h ∈ Sm) :
    ip h (c • g) = starRingEnd ℂ c * ip h g := by sorry
