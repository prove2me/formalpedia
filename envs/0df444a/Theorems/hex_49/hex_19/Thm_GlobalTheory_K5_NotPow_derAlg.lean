-- Prove2me | Theorems.hex_49.hex_19.Thm_GlobalTheory_K5_NotPow_derAlg
-- name    : GlobalTheory.K5.NotPow.derAlg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:24:11.32968+00:00
-- url     : https://prove2.me/theorems/49192213-a387-464b-b284-e8867041edff
-- title:
--   Not Pow: der Alg
-- statement:
--   The Not Pow construction uses the der Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QNotPthPowInClosureAlgebraicPadicInt.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QNotPthPowInClosureAlgebraicPadicInt.lean#L22-L24

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_2a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsQDerivationCompletionZpStatement
import Definitions.hex_b4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationExtendPadicLaurentToClosureStatement
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationEqZeroOfIsAlgebraicOverPadicIntegersStatement
import Definitions.hex_f0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulMemSpanAlgebraicOverPadicIntegersStatement
import Definitions.hex_4b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulLinearIndependentAlgebraicOverPadicInteStatement
import Definitions.hex_fa.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeNatCastCompletedLaurentRingOfPrimeStatement
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqPrimePowMulNotDvdCompletedLaurentStatement
import Definitions.hex_79.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QNotPthPowInClosureAlgebraicPadicInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.NotPow

theorem GlobalTheory.K5.NotPow.derAlg (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω] (h : IsClo p Ω)
    (E : Derivation ℤ Ω Ω) (hE : ∀ r : ℤ_[p], E (algebraMap (O0 p) Ω (algebraMap ℤ_[p] (O0 p) r)) = 0) :
    ∀ x : Ω, IsAlgZp p x → E x = 0 := by sorry
