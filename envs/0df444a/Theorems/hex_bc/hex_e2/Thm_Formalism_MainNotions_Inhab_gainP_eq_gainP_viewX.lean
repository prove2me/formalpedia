-- Prove2me | Theorems.hex_bc.hex_e2.Thm_Formalism_MainNotions_Inhab_gainP_eq_gainP_viewX
-- name    : Formalism.MainNotions.Inhab.gainP_eq_gainP_viewX
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:07:55.898227+00:00
-- url     : https://prove2.me/theorems/bce2c4ba-9486-5989-8c62-7e05b71c1ff3
-- title:
--   Inhab: gain P eq gain P view X
-- statement:
--   The Inhab construction uses the gain P eq gain P view X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L41-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L41-L41

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (a b : G.HH D → ℤ)

theorem Formalism.MainNotions.Inhab.gainP_eq_gainP_viewX (p j : ℕ) : G.gainP X K a b p j = GC.gainP (viewX X) K a b p j := by sorry
