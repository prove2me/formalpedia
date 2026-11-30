-- Prove2me | Theorems.hex_89.hex_d1.Thm_Formalism_MainNotions_RadialRules_crystalline_lift_of_theorem_c
-- name    : Formalism.MainNotions.RadialRules.crystalline_lift_of_theorem_c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:38:02.904544+00:00
-- url     : https://prove2.me/theorems/89d1e3e6-c257-5eb3-a09f-5ae4cea43acf
-- title:
--   Radial Rules: crystalline lift of theorem c
-- statement:
--   The Radial Rules construction uses the crystalline lift of theorem c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ResidualIrreducibilityFormsEquivalent.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ResidualIrreducibilityFormsEquivalent.lean#L36-L36

import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions

theorem Formalism.MainNotions.RadialRules.crystalline_lift_of_theorem_c (D : Formalism.BasicNotions.D7) (C : ℝ) (h : ChoiceOfModulusAndDiscriminant.aux₃ D C) : RadialRules.adm9 D C := by sorry
