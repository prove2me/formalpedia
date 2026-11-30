-- Prove2me | Theorems.hex_62.hex_2e.Thm_Formalism_IndefR_Fock_Alg_opPow_mem
-- name    : Formalism.IndefR.Fock.Alg.opPow_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:43:52.071156+00:00
-- url     : https://prove2.me/theorems/622eb6c6-b9c3-5c95-b9a5-b9089ea46178
-- title:
--   Alg: op Pow mem
-- statement:
--   The Alg construction uses the op Pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L70-L72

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

theorem Formalism.IndefR.Fock.Alg.opPow_mem (h : IsCCR Sm aP aM) (hv : v ∈ Sm) (k : ι →₀ ℕ) : opPow aP k v ∈ Sm := by sorry
