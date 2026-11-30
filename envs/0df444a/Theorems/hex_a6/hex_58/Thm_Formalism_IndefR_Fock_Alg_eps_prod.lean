-- Prove2me | Theorems.hex_a6.hex_58.Thm_Formalism_IndefR_Fock_Alg_eps_prod
-- name    : Formalism.IndefR.Fock.Alg.eps_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:44:02.148005+00:00
-- url     : https://prove2.me/theorems/a658ad8b-affb-5414-a974-7aa3a38b6dd5
-- title:
--   Alg: eps prod
-- statement:
--   The Alg construction uses the eps prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L409-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L409-L417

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

theorem Formalism.IndefR.Fock.Alg.eps_prod {m n pS pT : ℕ} {εS : Fin n → ℝ} {εT : Fin m → ℝ}
    (hεS : ∀ a, (εS a = 1 ∧ a.val < pS) ∨ (εS a = -1 ∧ pS ≤ a.val))
    (hεT : ∀ a, (εT a = 1 ∧ a.val < pT) ∨ (εT a = -1 ∧ pT ≤ a.val)) (i : Fin m) (c : Fin n) :
    (εT i : ℂ) * (εS c : ℂ) = if PosF pS pT i c then 1 else -1 := by sorry
