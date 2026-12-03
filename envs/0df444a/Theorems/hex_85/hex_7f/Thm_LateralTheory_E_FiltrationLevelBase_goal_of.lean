-- Prove2me | Theorems.hex_85.hex_7f.Thm_LateralTheory_E_FiltrationLevelBase_goal_of
-- name    : LateralTheory.E.FiltrationLevelBase.goal_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:25.18384+00:00
-- url     : https://prove2.me/theorems/857f3bc3-aaba-5a4c-bd5e-f764071c5c5b
-- title:
--   Filtration Level Base: goal of
-- statement:
--   The Filtration Level Base construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltrationLevelBase.lean#L83-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltrationLevelBase.lean#L83-L84

import Definitions.hex_93.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanCokernel
import Definitions.hex_a8.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanRelations
import Definitions.hex_4d.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelBase
import Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of
import Theorems.hex_09.hex_42.Thm_LateralTheory_E_E8_goal_of
import Theorems.hex_df.hex_1a.Thm_LateralTheory_E_LeafDiagCut_goal_of
import Theorems.hex_f3.hex_a3.Thm_LateralTheory_E_LeafGhostCut_goal_of
import Theorems.hex_19.hex_64.Thm_LateralTheory_E_StalkCut_goal_of
import Theorems.hex_86.hex_ad.Thm_LateralTheory_E_t_E2Cut_goal_of
import Theorems.hex_cf.hex_22.Thm_LateralTheory_E_t_E3Cut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
  LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.FiltrationLevelBase

theorem LateralTheory.E.FiltrationLevelBase.goal_of (h0 : Step0) : LateralTheory.E.RelDescPf.LevelInj := by sorry
