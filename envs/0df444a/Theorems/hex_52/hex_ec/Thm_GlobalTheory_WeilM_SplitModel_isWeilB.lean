-- Prove2me | Theorems.hex_52.hex_ec.Thm_GlobalTheory_WeilM_SplitModel_isWeilB
-- name    : GlobalTheory.WeilM.SplitModel.isWeilB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:24:01.283269+00:00
-- url     : https://prove2.me/theorems/52ec8dff-5fbb-50d3-a396-6d940c2077d0
-- title:
--   Split Model: is Weil B
-- statement:
--   The Split Model construction uses the is Weil B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L314-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L314-L351

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_WeilM_IsUWeilB_isWeilB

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

theorem GlobalTheory.WeilM.SplitModel.isWeilB (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (χ : (K × K)ˣ →* Circle) (hχ : ResEtaPow (R := K) (E := K × K) ⊥ χ 1) :
    IsWeilB (sw K) (sbClass K) ψ (xi K) (J₁ K) (J₁ K) (darb (J₁ K) herm_one) χ (om (lamOf χ) (J₁ K)) := by sorry
