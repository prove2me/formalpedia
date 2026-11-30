-- Prove2me | Theorems.hex_d1.hex_bf.Thm_GlobalTheory_LocalDivisor_ord_intCast
-- name    : GlobalTheory.LocalDivisor.ord_intCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:06:35.33573+00:00
-- url     : https://prove2.me/theorems/d1bfce70-b381-4716-896a-03c64823498b
-- title:
--   Local Divisor: ord int Cast
-- statement:
--   The Local Divisor construction uses the ord int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L125-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L125-L136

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

theorem GlobalTheory.LocalDivisor.ord_intCast (P : HeightOneSpectrum (𝓞 E)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hP : (ℓ : 𝓞 E) ∈ P.asIdeal) {z : ℤ} (hz : z ≠ 0) :
    ord P (z : E) = padicValInt ℓ z * ord P (ℓ : E) := by sorry
