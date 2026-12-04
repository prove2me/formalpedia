-- Prove2me | Theorems.hex_65.hex_c6.Thm_GlobalTheory_IntegralAdeleProducts_intAf_mul
-- name    : GlobalTheory.IntegralAdeleProducts.intAf_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:18.741329+00:00
-- url     : https://prove2.me/theorems/65c68864-6016-5186-9f6a-f4f5c1167fc4
-- title:
--   Integral Adele Products: int Af mul
-- statement:
--   The Integral Adele Products construction uses the int Af mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntAEMulMem.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntAEMulMem.lean#L10-L12

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ee.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAEMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IntegralAdeleProducts

theorem GlobalTheory.IntegralAdeleProducts.intAf_mul {F : Type} [Field F] [NumberField F] {a b : FiniteAdeleRing (𝓞 F) F}
    (ha : a ∈ HeckeCharacterZeroLocus.ThmBIn.intAf F) (hb : b ∈ HeckeCharacterZeroLocus.ThmBIn.intAf F) : a * b ∈ HeckeCharacterZeroLocus.ThmBIn.intAf F := by sorry
