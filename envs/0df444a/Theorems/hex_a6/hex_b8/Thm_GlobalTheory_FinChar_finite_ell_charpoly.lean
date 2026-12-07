-- Prove2me | Theorems.hex_a6.hex_b8.Thm_GlobalTheory_FinChar_finite_ell_charpoly
-- name    : GlobalTheory.FinChar.finite_ell_charpoly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:35:09.180018+00:00
-- url     : https://prove2.me/theorems/a6b869e7-c97e-5abf-bddd-3b3369b23b84
-- title:
--   Fin Char: finite ell charpoly
-- statement:
--   The Fin Char construction uses the finite ell charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEllipticCharpolyCompactSection.lean#L21-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteEllipticCharpolyCompactSection.lean#L21-L77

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

theorem GlobalTheory.FinChar.finite_ell_charpoly : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (S : Set (Pl E)), IsSection S → ∀ C : ∀ w : Pl E, Set (GLw n w), (∀ w, IsCompact (C w)) → (∀ᶠ w in cofinite, C w ⊆ GlobalTheory.LFun.KGL w n) → {P : E[X] | P ∈ Ell E n ∧ ∀ w ∈ S, ∃ g ∈ C w, g.val.charpoly = atPl w P}.Finite := by sorry
