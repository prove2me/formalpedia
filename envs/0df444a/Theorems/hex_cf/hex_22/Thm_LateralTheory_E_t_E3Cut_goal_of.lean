-- Prove2me | Theorems.hex_cf.hex_22.Thm_LateralTheory_E_t_E3Cut_goal_of
-- name    : LateralTheory.E.t_E3Cut.goal_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:17.209978+00:00
-- url     : https://prove2.me/theorems/cf22e2bb-2ca5-5675-9cc3-62fa9897f0b2
-- title:
--   t E3 Cut: goal of
-- statement:
--   The t E3 Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleBaseChangeFractionFieldIndEtaleOverPolynomi.lean#L157-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleBaseChangeFractionFieldIndEtaleOverPolynomi.lean#L157-L169

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_84.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEThree
import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E3Cut

theorem LateralTheory.E.t_E3Cut.goal_of (h1 : AlgResProps) (h2 : Base) (h3 : Step) (h4 : Global) : LateralTheory.E.EtaleChapterEThree := by sorry
