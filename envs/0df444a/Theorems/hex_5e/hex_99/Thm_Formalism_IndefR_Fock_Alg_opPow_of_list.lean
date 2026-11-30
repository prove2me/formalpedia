-- Prove2me | Theorems.hex_5e.hex_99.Thm_Formalism_IndefR_Fock_Alg_opPow_of_list
-- name    : Formalism.IndefR.Fock.Alg.opPow_of_list
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:54:03.091834+00:00
-- url     : https://prove2.me/theorems/5e99a2cc-2c75-4373-9882-f6921d473361
-- title:
--   Alg: op Pow of list
-- statement:
--   The Alg construction uses the op Pow of list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L62-L68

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

theorem Formalism.IndefR.Fock.Alg.opPow_of_list (h : IsCCR Sm aP aM) (hv : v ∈ Sm) (k : ι →₀ ℕ) (l : List ι)
    (hl : (l : Multiset ι) = Finsupp.toMultiset k) : opPow aP k v = lpow aP l v := by sorry
