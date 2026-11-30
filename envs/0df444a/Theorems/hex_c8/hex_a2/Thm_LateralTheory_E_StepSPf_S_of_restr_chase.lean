-- Prove2me | Theorems.hex_c8.hex_a2.Thm_LateralTheory_E_StepSPf_S_of_restr_chase
-- name    : LateralTheory.E.StepSPf.S_of_restr_chase
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:58:29.939696+00:00
-- url     : https://prove2.me/theorems/c8a21c57-8895-5c0f-9817-f731af5c580e
-- title:
--   Step SPf: S of restr chase
-- statement:
--   The Step SPf construction uses the S of restr chase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagramChase.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagramChase.lean#L31-L38

import Definitions.hex_62.hex_dd.Def_Development_EtaleCohomology_EtaleSheaves_ContStepPf
import Definitions.hex_9f.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf
open LateralTheory LateralTheory.E LateralTheory.E.StepSPf

theorem LateralTheory.E.StepSPf.S_of_restr_chase (hR : Restr) (hC : DiagramChase₂) : LateralTheory.E.ContStepPf.StepS := by sorry
