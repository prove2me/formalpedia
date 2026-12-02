-- Prove2me | Theorems.hex_85.hex_7e.Thm_Formalism_MainNotions_G_GramWindowAlt_kap_facts
-- name    : Formalism.MainNotions.G.GramWindowAlt.kap_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T13:10:30.513852+00:00
-- url     : https://prove2.me/theorems/857ed123-27e8-5fa8-8604-48643931e748
-- title:
--   Gram Window Alt: kap facts
-- statement:
--   The Gram Window Alt construction uses the kap facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/InitialPointNumericBound.lean#L153-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/InitialPointNumericBound.lean#L153-L170

import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}

theorem Formalism.MainNotions.G.GramWindowAlt.kap_facts (hS : SegFacts C0 CE1 CE2 X) (CM : ℝ) (hCM : 1 ≤ CM) :
    lgA X.p X.L.a X.r ≤ kapS X ∧ 0 < kapS X ∧ kapS X ≤ D1r C0 CE1 CE2 X CM := by sorry
