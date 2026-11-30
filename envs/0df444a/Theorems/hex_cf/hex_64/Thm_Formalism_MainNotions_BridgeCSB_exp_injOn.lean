-- Prove2me | Theorems.hex_cf.hex_64.Thm_Formalism_MainNotions_BridgeCSB_exp_injOn
-- name    : Formalism.MainNotions.BridgeCSB.exp_injOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:09:56.109153+00:00
-- url     : https://prove2.me/theorems/cf643266-6c5b-54b5-ac69-718f7537aaf8
-- title:
--   Bridge CSB: exp inj On
-- statement:
--   The Bridge CSB construction uses the exp inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L481-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L481-L484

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
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}

theorem Formalism.MainNotions.BridgeCSB.exp_injOn {X Y : Mat k r} (hX : Fil 1 X) (hY : Fil 1 Y) (h : NormedSpace.exp X = NormedSpace.exp Y) :
    X = Y := by sorry
