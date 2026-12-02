-- Prove2me | Theorems.hex_c7.hex_e0.Thm_LateralTheory_E_PushGluePf_PushGlue_of
-- name    : LateralTheory.E.PushGluePf.PushGlue_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:15:55.333153+00:00
-- url     : https://prove2.me/theorems/c7e0f95f-51d1-542f-b769-63bb803441fc
-- title:
--   Push Glue Pf: Push Glue of
-- statement:
--   The Push Glue Pf construction uses the Push Glue of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushGluePf.lean#L70-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushGluePf.lean#L70-L88

import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Definitions.hex_c5.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_PushGluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.KillCokPf.Asm
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.PushGluePf

theorem LateralTheory.E.PushGluePf.PushGlue_of (hC : Coprod) : LateralTheory.E.KillCokPf.Glue.PushGlue := by sorry
