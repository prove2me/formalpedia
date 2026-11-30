-- Prove2me | Theorems.hex_d9.hex_a9.Thm_Formalism_MainNotions_BridgeCSB_exp_surj
-- name    : Formalism.MainNotions.BridgeCSB.exp_surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:53:06.954258+00:00
-- url     : https://prove2.me/theorems/d9a90486-317c-5d60-b568-2fbe00a6de72
-- title:
--   Bridge CSB: exp surj
-- statement:
--   The Bridge CSB construction uses the exp surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L750-L800
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L750-L800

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

theorem Formalism.MainNotions.BridgeCSB.exp_surj {g : Mat k r} (hg : g ∈ Nset k r) : ∃ X ∈ lieN k r, NormedSpace.exp X = g := by sorry
