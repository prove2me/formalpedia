-- Prove2me | Theorems.hex_ab.hex_a7.Thm_GlobalTheory_LFCompare_eq_zero_of_mul
-- name    : GlobalTheory.LFCompare.eq_zero_of_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:21:43.489765+00:00
-- url     : https://prove2.me/theorems/aba7e9c2-7062-5f29-bf77-5c1ffd6d41e0
-- title:
--   LFCompare: eq zero of mul
-- statement:
--   The LFCompare construction uses the eq zero of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/EqZeroOfMul.lean#L46-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/EqZeroOfMul.lean#L46-L62

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFCompare
open Polynomial
variable (K : Type) [Field K] [CharZero K]
variable {K}

theorem GlobalTheory.LFCompare.eq_zero_of_mul {f g : ℚ → K} (hf : f ∈ ratFn K) (hg : g ∈ ratFn K) (h : ∀ s, f s * g s = 0) {s₀ : ℚ}
    (h0 : g s₀ ≠ 0) (s : ℚ) : f s = 0 := by sorry
