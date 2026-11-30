-- Prove2me | Theorems.hex_9a.hex_8e.Thm_Formalism_IndefR_Fock_Alg_opPow_add_single
-- name    : Formalism.IndefR.Fock.Alg.opPow_add_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:45:02.971551+00:00
-- url     : https://prove2.me/theorems/9a8e5bb7-5d35-5707-b88c-ee2c5bbb03c9
-- title:
--   Alg: op Pow add single
-- statement:
--   The Alg construction uses the op Pow add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L78-L83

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

theorem Formalism.IndefR.Fock.Alg.opPow_add_single (h : IsCCR Sm aP aM) (hv : v ∈ Sm) (k : ι →₀ ℕ) (j : ι) :
    opPow aP (k + Finsupp.single j 1) v = aP j (opPow aP k v) := by sorry
