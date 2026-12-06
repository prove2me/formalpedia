-- Prove2me | Theorems.hex_6f.hex_aa.Thm_GlobalTheory_CharpolyInt_charpoly_coeff_det_int
-- name    : GlobalTheory.CharpolyInt.charpoly_coeff_det_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:52:46.143838+00:00
-- url     : https://prove2.me/theorems/6faa4541-d739-5c63-9724-22d9a86e0430
-- title:
--   Charpoly Int: charpoly coeff det int
-- statement:
--   The Charpoly Int construction uses the charpoly coeff det int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyIntegralUnitConstCoeffOfMemMaxCompact.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyIntegralUnitConstCoeffOfMemMaxCompact.lean#L9-L19

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_c8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyIntegralUnitConstCoeffOfMemMaxCompact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CharpolyInt

theorem GlobalTheory.CharpolyInt.charpoly_coeff_det_int {E : Type} [Field E] [NumberField E] {n : ℕ} (w : HeightOneSpectrum (𝓞 E))
    (A : Matrix (Fin n) (Fin n) (w.adicCompletion E)) (hA : ∀ i j, A i j ∈ w.adicCompletionIntegers E) :
    (∀ k, A.charpoly.coeff k ∈ w.adicCompletionIntegers E) ∧ A.det ∈ w.adicCompletionIntegers E := by sorry
