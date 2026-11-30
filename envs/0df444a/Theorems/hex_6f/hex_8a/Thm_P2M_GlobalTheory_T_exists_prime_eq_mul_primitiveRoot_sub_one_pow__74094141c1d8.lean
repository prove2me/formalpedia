-- Prove2me | Theorems.hex_6f.hex_8a.Thm_P2M_GlobalTheory_T_exists_prime_eq_mul_primitiveRoot_sub_one_pow__74094141c1d8
-- name    : P2M_GlobalTheory_T_exists_prime_eq_mul_primitiveRoot_sub_one_pow__74094141c1d8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:38:05.807917+00:00
-- url     : https://prove2.me/theorems/6f8ab6cd-6bfe-5176-ab77-c7ee8126f37e
-- title:
--   P2 M Global Theory T exists prime eq mul primitive Root sub one pow  74094141c1d8: P2 M Global Theory T exists prime eq mul primitive Root sub one pow  74094141c1d8
-- statement:
--   The P2 M Global Theory T exists prime eq mul primitive Root sub one pow  74094141c1d8 construction uses the P2 M Global Theory T exists prime eq mul primitive Root sub one pow  74094141c1d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimeEqMulPrimitiveRootSubOnePowStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPrimeEqMulPrimitiveRootSubOnePowStatement.lean#L10-L11

import Mathlib
import Definitions.hex_8a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimeEqMulPrimitiveRootSubOnePow
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_13.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimeEqMulPrimitiveRootSubOnePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.Decomp TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_prime_eq_mul_primitiveRoot_sub_one_pow__74094141c1d8 : ∀ (l : ℕ) [Fact l.Prime] (H : ℕ) (ζ : PadicComplex l), IsPrimitiveRoot ζ (l ^ (1 + n0 l H)) → ∃ u : PadicComplex l, ‖u‖ ≤ 1 ∧ (l : PadicComplex l) = u * (ζ - 1) ^ H := by sorry

alias «GlobalTheory».«T».«exists_prime_eq_mul_primitiveRoot_sub_one_pow'» := P2M_GlobalTheory_T_exists_prime_eq_mul_primitiveRoot_sub_one_pow__74094141c1d8
