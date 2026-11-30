-- Prove2me | Theorems.hex_b3.hex_15.Thm_GlobalTheory_WeilM_SplitModel_om_impl
-- name    : GlobalTheory.WeilM.SplitModel.om_impl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:46:43.38652+00:00
-- url     : https://prove2.me/theorems/b31574cd-5ab2-53b4-9205-be45779d3173
-- title:
--   Split Model: om impl
-- statement:
--   The Split Model construction uses the om impl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L110-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L110-L116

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

theorem GlobalTheory.WeilM.SplitModel.om_impl (ψ : AddChar K ℂ) (lam : Kˣ →* ℂ) (J : Matrix ι ι (K × K)) (hJ : IsHerm (sw K) J) (g : UG (sw K) J)
    (w : Matrix Unit ι (K × K)) (φ : (ι → K) → ℂ) :
    om lam J g ((darb J hJ).rho ψ w φ) = (darb J hJ).rho ψ (actB (sw K) g w) (om lam J g φ) := by sorry
