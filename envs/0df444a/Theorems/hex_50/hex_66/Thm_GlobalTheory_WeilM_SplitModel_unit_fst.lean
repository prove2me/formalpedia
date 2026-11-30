-- Prove2me | Theorems.hex_50.hex_66.Thm_GlobalTheory_WeilM_SplitModel_unit_fst
-- name    : GlobalTheory.WeilM.SplitModel.unit_fst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:46:45.859973+00:00
-- url     : https://prove2.me/theorems/50667782-abe6-5fcc-9579-5e3baca9b6c9
-- title:
--   Split Model: unit fst
-- statement:
--   The Split Model construction uses the unit fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L69-L75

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

theorem GlobalTheory.WeilM.SplitModel.unit_fst (J : Matrix ι ι (K × K)) (g : UG (sw K) J) :
    ((g₁ J g : GL ι K) : Matrix ι ι K)ᵀ * J.map Prod.fst *
      ((g : GL ι (K × K)) : Matrix ι ι (K × K)).map Prod.snd = J.map Prod.fst := by sorry
