-- Prove2me | Theorems.hex_72.hex_31.Thm_Formalism_MainNotions_BridgeCSB_Pg_of_mem_nP
-- name    : Formalism.MainNotions.BridgeCSB.Pg_of_mem_nP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:12:36.109878+00:00
-- url     : https://prove2.me/theorems/723189df-f977-59cf-ab19-17715e7f7962
-- title:
--   Bridge CSB: Pg of mem n P
-- statement:
--   The Bridge CSB construction uses the Pg of mem n P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L872-L875
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L872-L875

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}

theorem Formalism.MainNotions.BridgeCSB.Pg_of_mem_nP {p q : ℕ} {Y : Mat k r} (hY : Y ∈ nP (k := k) (r := r) p) :
    Pg q Y = if p = q then Y else 0 := by sorry
