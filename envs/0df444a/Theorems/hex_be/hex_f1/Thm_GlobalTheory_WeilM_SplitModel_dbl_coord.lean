-- Prove2me | Theorems.hex_be.hex_f1.Thm_GlobalTheory_WeilM_SplitModel_dbl_coord
-- name    : GlobalTheory.WeilM.SplitModel.dbl_coord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:48.319132+00:00
-- url     : https://prove2.me/theorems/bef1f05d-0dc1-54ae-8704-18e2c08db4bd
-- title:
--   Split Model: dbl coord
-- statement:
--   The Split Model construction uses the dbl coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L148-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L148-L150

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal Classical
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SplitModel
variable {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Invertible (2 : K)]
omit [Invertible (2 : K)]

theorem GlobalTheory.WeilM.SplitModel.dbl_coord : IsDblCoord (sw K) (xi K) (J₁ K) (J₁ K) (darb (J₁ K) herm_one) (darb (dbl (J₁ K)) herm_dbl) := by sorry
