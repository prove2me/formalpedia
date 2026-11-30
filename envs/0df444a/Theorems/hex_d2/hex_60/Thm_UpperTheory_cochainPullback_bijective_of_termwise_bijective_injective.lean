-- Prove2me | Theorems.hex_d2.hex_60.Thm_UpperTheory_cochainPullback_bijective_of_termwise_bijective_injective
-- name    : UpperTheory.cochainPullback_bijective_of_termwise_bijective_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:55:27.105477+00:00
-- url     : https://prove2.me/theorems/d2602f41-72c3-5c0b-92eb-254d05403076
-- title:
--   Upper Theory: cochain Pullback bijective of termwise bijective injective
-- statement:
--   The Upper Theory construction uses the cochain Pullback bijective of termwise bijective injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CochainPullbackBijectiveOfTermwiseBijectiveInjec.lean#L201-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CochainPullbackBijectiveOfTermwiseBijectiveInjec.lean#L201-L219

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_96.hex_6b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RedShDefs
import Definitions.hex_51.hex_ca.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CochainPullbackBijectiveOfTermwiseBijectiveInjec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory.ColFilt UpperTheory.TruncCx

theorem UpperTheory.cochainPullback_bijective_of_termwise_bijective_injective :
    ∀ (R : Type) [CommRing R] (I : Cx R) [I.IsStrictlyGE 0], (∀ n, Injective (I.X n)) → ∀ {K L : Cx R} [K.IsStrictlyLE 0] [L.IsStrictlyLE 0] (g : K ⟶ L) (m : ℤ), (∀ p : ℤ, (∀ n, n < m + p → Function.Bijective (cpull ((CochainComplex.singleFunctor (Shv R) 0).map (g.f p)) I n)) ∧ Function.Injective (cpull ((CochainComplex.singleFunctor (Shv R) 0).map (g.f p)) I (m + p))) → (∀ n, n < m → Function.Bijective (cpull g I n)) ∧ Function.Injective (cpull g I m) := by sorry
