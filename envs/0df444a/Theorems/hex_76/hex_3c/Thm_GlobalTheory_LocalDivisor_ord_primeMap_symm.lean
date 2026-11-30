-- Prove2me | Theorems.hex_76.hex_3c.Thm_GlobalTheory_LocalDivisor_ord_primeMap_symm
-- name    : GlobalTheory.LocalDivisor.ord_primeMap_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:06:02.471574+00:00
-- url     : https://prove2.me/theorems/763c25c4-39e3-5abb-a31d-38abf4fb9455
-- title:
--   Local Divisor: ord prime Map symm
-- statement:
--   The Local Divisor construction uses the ord prime Map symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L178-L181

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.LocalDivisor.ord_primeMap_symm (τ : E ≃+* E) (hτ : ∀ x, τ (τ x) = x) (P : HeightOneSpectrum (𝓞 E))
    (a : E) : ord P (τ a) = ord (primeMap τ P) a := by sorry
