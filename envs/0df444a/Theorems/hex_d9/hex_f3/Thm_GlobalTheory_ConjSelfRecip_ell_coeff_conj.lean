-- Prove2me | Theorems.hex_d9.hex_f3.Thm_GlobalTheory_ConjSelfRecip_ell_coeff_conj
-- name    : GlobalTheory.ConjSelfRecip.ell_coeff_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:30:01.144696+00:00
-- url     : https://prove2.me/theorems/d9f37353-ee5e-5c0c-9958-c70b8fbb99a8
-- title:
--   Conj Self Recip: ell coeff conj
-- statement:
--   The Conj Self Recip construction uses the ell coeff conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticPolyConjSelfReciprocalCoeff.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticPolyConjSelfReciprocalCoeff.lean#L10-L22

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_2e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticCharpolySelfReciprocal
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticPolyConjSelfReciprocalCoeff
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
open GlobalTheory GlobalTheory.ConjSelfRecip

theorem GlobalTheory.ConjSelfRecip.ell_coeff_conj : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (P : E[X]), P ∈ Ell E n →
    P.coeff 0 ≠ 0 ∧ ∀ k ≤ n, P.coeff 0 * IsCMField.complexConj E (P.coeff k) = P.coeff (n - k) := by sorry
