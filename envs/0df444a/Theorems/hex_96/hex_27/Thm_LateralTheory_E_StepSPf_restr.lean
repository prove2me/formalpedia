-- Prove2me | Theorems.hex_96.hex_27.Thm_LateralTheory_E_StepSPf_restr
-- name    : LateralTheory.E.StepSPf.restr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:58:49.226248+00:00
-- url     : https://prove2.me/theorems/962722c1-63de-4d66-9e68-a1806e70bfa2
-- title:
--   Step SPf: restr
-- statement:
--   The Step SPf construction uses the restr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagramChase.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagramChase.lean#L45-L66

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

theorem LateralTheory.E.StepSPf.restr : Restr := by sorry
