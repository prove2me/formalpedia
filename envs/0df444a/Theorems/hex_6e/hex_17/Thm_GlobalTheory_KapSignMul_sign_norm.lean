-- Prove2me | Theorems.hex_6e.hex_17.Thm_GlobalTheory_KapSignMul_sign_norm
-- name    : GlobalTheory.KapSignMul.sign_norm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:40.006835+00:00
-- url     : https://prove2.me/theorems/6e1704b4-1c81-53bc-8f82-f213376587c6
-- title:
--   Kap Sign Mul: sign norm
-- statement:
--   The Kap Sign Mul construction uses the sign norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaSignMultiplicative.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaSignMultiplicative.lean#L30-L39

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_37.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetChangeOfBasesStatement
import Definitions.hex_83.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAevalOrthogonalRangeUnitarySelfReciprocalStatement
import Definitions.hex_51.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetNeZeroOfKerOrthStatement
import Definitions.hex_8c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryConjMapsKerAevalBasisAndGramStatement
import Definitions.hex_b7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaSignMultiplicative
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
noncomputable section
open GlobalTheory GlobalTheory.KapSignMul
variable {K : Type} [Field K]

theorem GlobalTheory.KapSignMul.sign_norm [Valued K (WithZero (Multiplicative ℤ))] (σ : K →+* K) (hσ : ∀ x, Valued.v (σ x) = Valued.v x)
    {d : K} (hd : d ≠ 0) (x : K) : (-1 : ℂ) ^ ordL (σ d * d * x) = (-1 : ℂ) ^ ordL x := by sorry
