-- Prove2me | Theorems.hex_75.hex_d9.Thm_GlobalTheory_PrimeIdemExists_prod_ext
-- name    : GlobalTheory.PrimeIdemExists.prod_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:23:39.475316+00:00
-- url     : https://prove2.me/theorems/75d9f061-9760-576b-a198-e8a22f9f12bd
-- title:
--   Prime Idem Exists: prod ext
-- statement:
--   The Prime Idem Exists construction uses the prod ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsPrimeIdempotentCMField.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsPrimeIdempotentCMField.lean#L36-L38

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_e8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmConjugationOnPrimesProperties
import Definitions.hex_6a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmExtensionAdelesStandardModelDictionaryStatement
import Definitions.hex_0a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AdeleIdemPrimeCriterion
import Definitions.hex_38.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPrimeIdempotentCMField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Complex Classical HeckeCharacterZeroLocus.ThmBIn
open scoped TensorProduct ContDiff nonZeroDivisors
open GlobalTheory GlobalTheory.PrimeIdemExists

theorem GlobalTheory.PrimeIdemExists.prod_ext {K : Type} [Field K] [NumberField K] {M : Type} {a b : M × FiniteAdeleRing (𝓞 K) K}
    (h1 : a.1 = b.1) (h2 : ∀ P, a.2 P = b.2 P) : a = b := by sorry
