-- Prove2me | Theorems.hex_c0.hex_55.Thm_Formalism_MainNotions_BridgeCSB_Fil_pow_sub_pow
-- name    : Formalism.MainNotions.BridgeCSB.Fil.pow_sub_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:56.704021+00:00
-- url     : https://prove2.me/theorems/c055fb7a-c6a5-5244-8f0a-cccb4578b348
-- title:
--   Fil: pow sub pow
-- statement:
--   The Fil construction uses the pow sub pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L444-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L444-L454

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

theorem Formalism.MainNotions.BridgeCSB.Fil.pow_sub_pow {X Y : Mat k r} {p : ℕ} (hX : Fil 1 X) (hY : Fil 1 Y) (h : Fil p (X - Y)) (m : ℕ) :
    Fil (p + m) (X ^ (m + 1) - Y ^ (m + 1)) := by sorry
