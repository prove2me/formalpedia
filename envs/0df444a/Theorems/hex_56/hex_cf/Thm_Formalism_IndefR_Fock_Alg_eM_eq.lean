-- Prove2me | Theorems.hex_56.hex_cf.Thm_Formalism_IndefR_Fock_Alg_eM_eq
-- name    : Formalism.IndefR.Fock.Alg.eM_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:34:02.806244+00:00
-- url     : https://prove2.me/theorems/56cf6c75-16c8-41cd-b1ab-5f5aa0fafffb
-- title:
--   Alg: e M eq
-- statement:
--   The Alg construction uses the e M eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L437-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L437-L438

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
variable {m n : ℕ}

theorem Formalism.IndefR.Fock.Alg.eM_eq (GS : Matrix (Fin n) (Fin n) ℂ) (GT : Matrix (Fin m) (Fin m) ℂ) (ξ : ℂ) (z w : Matrix (Fin m) (Fin n) ℂ) :
    eM GS GT ξ z w = 2 * (ξ * tt GS GT z w).re := by sorry
