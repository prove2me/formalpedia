-- Prove2me | Theorems.hex_8a.hex_1b.Thm_GlobalTheory_MomGood_inOK_iff_mem_OK
-- name    : GlobalTheory.MomGood.inOK_iff_mem_OK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:45:11.839271+00:00
-- url     : https://prove2.me/theorems/8a1b5939-b9d8-59e7-95e4-a09f1eb27e92
-- title:
--   Mom Good: in OK iff mem OK
-- statement:
--   The Mom Good construction uses the in OK iff mem OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/GoodLiftsLatticeMapMemSetupGoodLifts.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/GoodLiftsLatticeMapMemSetupGoodLifts.lean#L10-L10

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts
import Definitions.hex_17.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodLiftsLatticeMapMemSetupGoodLifts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open GlobalTheory GlobalTheory.MomGood

theorem GlobalTheory.MomGood.inOK_iff_mem_OK (d : ℕ) (z : ℂ) : GlobalTheory.MomOne.InOK d z ↔ z ∈ JMB.OK d := by sorry
