-- Prove2me | Theorems.hex_b1.hex_fe.Thm_GlobalTheory_T_hypercohomologyPullback_bijective_of_termwise_bijective
-- name    : GlobalTheory.T.hypercohomologyPullback_bijective_of_termwise_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:56:04.795543+00:00
-- url     : https://prove2.me/theorems/b1fec7ef-eca9-52d6-b5fb-8ce0cec9270f
-- title:
--   T: hypercohomology Pullback bijective of termwise bijective
-- statement:
--   The T construction uses the hypercohomology Pullback bijective of termwise bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyPullbackBijectiveOfTermwiseBijectStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HypercohomologyPullbackBijectiveOfTermwiseBijectStatement.lean#L7-L8

import Mathlib
import Definitions.hex_72.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfTermwiseBiject
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_cf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBijectiveOfTermwiseBijectStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hypercohomologyPullback_bijective_of_termwise_bijective : ∀ (R : Type) [CommRing R] (I : Cx R) [I.IsStrictlyGE 0], (∀ n, Injective (I.X n)) → ∀ {K L : Cx R} [K.IsStrictlyLE 0] [L.IsStrictlyLE 0] (g : K ⟶ L), (∀ p n, Function.Bijective (cpull ((CochainComplex.singleFunctor (Shv R) 0).map (g.f p)) I n)) → ∀ n, Function.Bijective (cpull g I n) := by sorry
