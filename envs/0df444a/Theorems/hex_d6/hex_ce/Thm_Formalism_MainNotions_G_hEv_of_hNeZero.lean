-- Prove2me | Theorems.hex_d6.hex_ce.Thm_Formalism_MainNotions_G_hEv_of_hNeZero
-- name    : Formalism.MainNotions.G.hEv_of_hNeZero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:34:50.886859+00:00
-- url     : https://prove2.me/theorems/d6ce7018-8adb-5307-a568-e250f66c7707
-- title:
--   G: h Ev of h Ne Zero
-- statement:
--   The G construction uses the h Ev of h Ne Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/NotIsCsOfGIdx.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/NotIsCsOfGIdx.lean#L20-L24

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_63.hex_56.Def_Development_AutomorphicArithmetic_OrbitLabellings_NotIsCsOfGIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G

theorem Formalism.MainNotions.G.hEv_of_hNeZero {D : D7} {p : ℕ} (hp : p.Prime) (hN : HNeZero D.host p) : HEv D p := by sorry
