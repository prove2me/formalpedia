-- Prove2me | Theorems.hex_9e.hex_6d.Thm_GlobalTheory_FinChar_norm_coeff_le_of_mem_ell
-- name    : GlobalTheory.FinChar.norm_coeff_le_of_mem_ell
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:34:38.258561+00:00
-- url     : https://prove2.me/theorems/9e6d4a9e-8e48-5030-b2cb-94a9c76d33bc
-- title:
--   Fin Char: norm coeff le of mem ell
-- statement:
--   The Fin Char construction uses the norm coeff le of mem ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEllipticCharpolyCompactSection.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEllipticCharpolyCompactSection.lean#L14-L19

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_6e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyCoeffsValuedBoundedOnCompactGLStatement
import Definitions.hex_31.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyIntegralUnitConstCoeffOfMemMaxCompactStatement
import Definitions.hex_e5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationEqOrConjOfUnderMaximalRealSubfieldEqStatement
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticPolyConjSelfReciprocalCoeffStatement
import Definitions.hex_81.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfBoundedEmbeddingsAndValuationsStatement
import Definitions.hex_0c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEllipticCharpolyCompactSection
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open GlobalTheory GlobalTheory.FinChar

theorem GlobalTheory.FinChar.norm_coeff_le_of_mem_ell (E : Type) [Field E] (n : ℕ) (P : E[X]) (hP : P ∈ Ell E n) (τ : E →+* ℂ) (k : ℕ) :
    ‖τ (P.coeff k)‖ ≤ (2 : ℝ) ^ n := by sorry
