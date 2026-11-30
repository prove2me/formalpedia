-- Prove2me | Theorems.hex_bc.hex_15.Thm_Formalism_IndefR_Fock_Alg_trace_single_mul_single
-- name    : Formalism.IndefR.Fock.Alg.trace_single_mul_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:19:53.135475+00:00
-- url     : https://prove2.me/theorems/bc15ce4e-6323-5ad0-a099-4fd89d004999
-- title:
--   Alg: trace single mul single
-- statement:
--   The Alg construction uses the trace single mul single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L427-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L427-L430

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

theorem Formalism.IndefR.Fock.Alg.trace_single_mul_single {p q : ℕ} (a : Fin p) (b b' : Fin q) (e : Fin p) (x y : ℂ) :
    (Matrix.single a b x * Matrix.single b' e y).trace = if b = b' ∧ a = e then x * y else 0 := by sorry
