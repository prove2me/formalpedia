-- Prove2me | Theorems.hex_b3.hex_b9.Thm_GlobalTheory_norm_surjective_of_norm_form
-- name    : GlobalTheory.norm_surjective_of_norm_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:57:09.688154+00:00
-- url     : https://prove2.me/theorems/b3b9b76f-c631-5550-9763-b1f2387b99ae
-- title:
--   Global Theory: norm surjective of norm form
-- statement:
--   The Global Theory construction uses the norm surjective of norm form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/C1FieldNormSurjective.lean#L8-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/C1FieldNormSurjective.lean#L8-L48

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_d5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraNormEqHomogeneousPolynomialInCoordinatesStatement
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_C1FieldNormSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory

theorem GlobalTheory.norm_surjective_of_norm_form {K L : Type} [Field K] [Field L] [Algebra K L] (hC : IsFirstChernClassOfLineBundle K) (m : ℕ) (hm0 : 0 < m)
    (B : Module.Basis (Fin m) K L) (f : MvPolynomial (Fin m) K) (hf : f.IsHomogeneous m)
    (hnorm : ∀ x : L, Algebra.norm K x = MvPolynomial.eval (fun i => B.repr x i) f)
    (hpow : ∀ a : K, Algebra.norm K (algebraMap K L a) = a ^ m)
    (b : K) : ∃ x : L, Algebra.norm K x = b := by sorry
