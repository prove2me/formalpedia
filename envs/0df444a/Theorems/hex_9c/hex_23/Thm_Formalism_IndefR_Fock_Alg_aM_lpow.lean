-- Prove2me | Theorems.hex_9c.hex_23.Thm_Formalism_IndefR_Fock_Alg_aM_lpow
-- name    : Formalism.IndefR.Fock.Alg.aM_lpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:41:50.470132+00:00
-- url     : https://prove2.me/theorems/9c23e6b9-fb20-5ca8-9de1-ddefa5dcfd30
-- title:
--   Alg: a M lpow
-- statement:
--   The Alg construction uses the a M lpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L85-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L85-L104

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

theorem Formalism.IndefR.Fock.Alg.aM_lpow (h : IsCCR Sm aP aM) (hv : v ∈ Sm) (i : ι) (hi : aM i v = 0) : ∀ l : List ι,
    aM i (lpow aP l v) = ((l.count i : ℕ) : ℂ) • lpow aP (l.erase i) v
  := by sorry
