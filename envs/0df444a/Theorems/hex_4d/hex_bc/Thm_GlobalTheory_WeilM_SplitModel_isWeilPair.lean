-- Prove2me | Theorems.hex_4d.hex_bc.Thm_GlobalTheory_WeilM_SplitModel_isWeilPair
-- name    : GlobalTheory.WeilM.SplitModel.isWeilPair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:11:08.051561+00:00
-- url     : https://prove2.me/theorems/4dbc3324-3a8c-57ca-8bee-a2833eae43cd
-- title:
--   Split Model: is Weil Pair
-- statement:
--   The Split Model construction uses the is Weil Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L361-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L361-L368

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Theorems.hex_b7.hex_00.Thm_GlobalTheory_WeilM_IsUWeilPair_isWeilPair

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
variable [Fintype K]
variable [TopologicalSpace K] [DiscreteTopology K] [IsTopologicalRing K]

theorem GlobalTheory.WeilM.SplitModel.isWeilPair (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (χA χB : (K × K)ˣ →* Circle)
    (hA : ResEtaPow (R := K) (E := K × K) ⊥ χA 1) (hB : ResEtaPow (R := K) (E := K × K) ⊥ χB 1) :
    IsWeilPair (sw K) (sbClass K) ψ (xi K) (J₁ K) (J₁ K) (darb (J₁ K) herm_one) χA χB
      ((om (lamOf χB) (J₁ K)).noncommCoprod (om (lamOf χA) (J₁ K)) (om_comm _ _)) := by sorry
