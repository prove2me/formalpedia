-- Prove2me | Theorems.hex_b8.hex_75.Thm_Formalism_IndefR_Fock_Alg_toMultiset_sub_single
-- name    : Formalism.IndefR.Fock.Alg.toMultiset_sub_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:09:23.324062+00:00
-- url     : https://prove2.me/theorems/b875d525-67b4-5ee7-b786-099c9fcc191c
-- title:
--   Alg: to Multiset sub single
-- statement:
--   The Alg construction uses the to Multiset sub single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L106-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L106-L114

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

theorem Formalism.IndefR.Fock.Alg.toMultiset_sub_single (k : ι →₀ ℕ) (i : ι) :
    Finsupp.toMultiset (k - Finsupp.single i 1) = (Finsupp.toMultiset k).erase i := by sorry
