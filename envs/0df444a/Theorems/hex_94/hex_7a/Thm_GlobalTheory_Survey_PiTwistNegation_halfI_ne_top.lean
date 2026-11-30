-- Prove2me | Theorems.hex_94.hex_7a.Thm_GlobalTheory_Survey_PiTwistNegation_halfI_ne_top
-- name    : GlobalTheory.Survey.PiTwistNegation.halfI_ne_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:46.211385+00:00
-- url     : https://prove2.me/theorems/947ab911-a267-557a-b61b-88084cdef2df
-- title:
--   Pi Twist Negation: half I ne top
-- statement:
--   The Pi Twist Negation construction uses the half I ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/PiTwistNegation.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/PiTwistNegation.lean#L32-L38

import Mathlib
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PiTwistNegation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.PiTwistNegation
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7}

theorem GlobalTheory.Survey.PiTwistNegation.halfI_ne_top (T : Core D) (i : Fin 2) : halfI T i ≠ ⊤ := by sorry
