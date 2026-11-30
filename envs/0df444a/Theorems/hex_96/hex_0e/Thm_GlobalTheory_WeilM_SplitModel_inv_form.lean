-- Prove2me | Theorems.hex_96.hex_0e.Thm_GlobalTheory_WeilM_SplitModel_inv_form
-- name    : GlobalTheory.WeilM.SplitModel.inv_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:23:38.276411+00:00
-- url     : https://prove2.me/theorems/960e6918-a64f-5503-9698-f3727af002c5
-- title:
--   Split Model: inv form
-- statement:
--   The Split Model construction uses the inv form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L195-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/AdelicAdmissibleSmul.lean#L195-L287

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
variable [Fintype K]

theorem GlobalTheory.WeilM.SplitModel.inv_form (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (l : ((Unit ⊕ Unit → K) → ℂ) →ₗ[ℂ] ℂ)
    (hl : ∀ (z : Matrix Unit Unit (K × K)) φ, l ((darb (dbl (J₁ K)) herm_dbl).rho ψ (z * (diagCols Unit : Matrix (Unit ⊕ Unit) Unit (K × K))ᵀ) φ) = l φ)
    (g : GL (Unit ⊕ Unit) K) (s : K) (hg : ((g : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K) *ᵥ fun _ => (1 : K)) = fun _ => s)
    (φ : (Unit ⊕ Unit → K) → ℂ) :
    l (fun x => φ (((g⁻¹ : GL _ K) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K) *ᵥ x)) = l φ := by sorry
