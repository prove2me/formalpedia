-- Prove2me | Theorems.hex_66.hex_e8.Thm_Formalism_IndefR_Fock_Alg_ip_sum_left
-- name    : Formalism.IndefR.Fock.Alg.ip_sum_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:45:03.95333+00:00
-- url     : https://prove2.me/theorems/66e85492-e4cb-5475-8ee1-5e879bf1aee6
-- title:
--   Alg: ip sum left
-- statement:
--   The Alg construction uses the ip sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L224-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L224-L235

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

theorem Formalism.IndefR.Fock.Alg.ip_sum_left (h : IsCCR Sm aP aM) (hs : IsSesq Sm ip) {β : Type} (S : Finset β) (c : β → ℂ)
    (f : β → X → ℂ) (hf : ∀ b ∈ S, f b ∈ Sm) {g : X → ℂ} (hg : g ∈ Sm) :
    ip (∑ b ∈ S, c b • f b) g = ∑ b ∈ S, c b * ip (f b) g := by sorry
