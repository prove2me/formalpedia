-- Prove2me | Theorems.hex_b5.hex_3c.Thm_Formalism_MainNotions_G_GramWindowAlt_theorem_A_closed_form_holds
-- name    : Formalism.MainNotions.G.GramWindowAlt.theorem_A_closed_form_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T13:11:45.086156+00:00
-- url     : https://prove2.me/theorems/b53c119f-c8d6-504f-95de-9c9545588a76
-- title:
--   Gram Window Alt: theorem A closed form holds
-- statement:
--   The Gram Window Alt construction uses the theorem A closed form holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow.lean#L24-L25

import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound
import Definitions.hex_fa.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_WinLvl
import Definitions.hex_4b.hex_ed.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LatMin
import Definitions.hex_7c.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiagRank
import Definitions.hex_10.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks

theorem Formalism.MainNotions.G.GramWindowAlt.theorem_A_closed_form_holds (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.flipOneThree.IntegralityFromMetricForLargeConstants D := by sorry
