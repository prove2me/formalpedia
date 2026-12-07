-- Prove2me | Theorems.hex_54.hex_da.Thm_GlobalTheory_UAut_Model_isConstTerm_zero
-- name    : GlobalTheory.UAut.Model.isConstTerm_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:39:23.794769+00:00
-- url     : https://prove2.me/theorems/54dab683-54d6-5cf6-ba31-ac386c3c9d4b
-- title:
--   Model: is Const Term zero
-- statement:
--   The Model construction uses the is Const Term zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsNotIsConstTerm.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsNotIsConstTerm.lean#L69-L71

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ContDiff
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.UAut.Model.isConstTerm_zero {r : ℕ} {C : Matrix (Fin n) (Fin r) E} {φ : GAd σ J → ℂ} (h : IsCuspidal σ J φ)
    (hC : 0 < r ∧ LinearIndependent E C.transpose ∧ Formalism.UG.cT (σ : E →+* E) C * J * C = 0) :
    IsConstTerm σ J C φ 0 := by sorry
