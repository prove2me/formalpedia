-- Prove2me | Theorems.hex_7c.hex_b1.Thm_GlobalTheory_ConjugateType_sum_neg
-- name    : GlobalTheory.ConjugateType.sum_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:53:49.27491+00:00
-- url     : https://prove2.me/theorems/7cb14d4f-430c-4bde-a776-f0ccb7b9a721
-- title:
--   Conjugate Type: sum neg
-- statement:
--   The Conjugate Type construction uses the sum neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugateUnitaryKTypeSameWeight.lean#L119-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugateUnitaryKTypeSameWeight.lean#L119-L120

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_37.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConjugateType
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.ConjugateType.sum_neg (μ θ : Fin k → ℝ) : ∑ a, μ a * (-θ) a = -∑ a, μ a * θ a := by sorry
