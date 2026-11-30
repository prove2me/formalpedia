-- Prove2me | Theorems.hex_5b.hex_f4.Thm_Formalism_MainNotions_BridgeCSB_Lc_surj
-- name    : Formalism.MainNotions.BridgeCSB.Lc_surj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:12:38.545896+00:00
-- url     : https://prove2.me/theorems/5bf48325-9789-5d89-a8a1-381e99219023
-- title:
--   Bridge CSB: Lc surj
-- statement:
--   The Bridge CSB construction uses the Lc surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L957-L965
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L957-L965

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

theorem Formalism.MainNotions.BridgeCSB.Lc_surj {X : Mat k r} (hX : X ∈ lieN k r) : ∃ x, Lc x = X := by sorry
