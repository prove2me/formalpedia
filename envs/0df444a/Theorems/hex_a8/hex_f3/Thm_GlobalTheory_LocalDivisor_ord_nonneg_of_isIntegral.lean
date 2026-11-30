-- Prove2me | Theorems.hex_a8.hex_f3.Thm_GlobalTheory_LocalDivisor_ord_nonneg_of_isIntegral
-- name    : GlobalTheory.LocalDivisor.ord_nonneg_of_isIntegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:06:09.016914+00:00
-- url     : https://prove2.me/theorems/a8f3b05b-4890-4ac5-89cf-dac64ae3d411
-- title:
--   Local Divisor: ord nonneg of is Integral
-- statement:
--   The Local Divisor construction uses the ord nonneg of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L21-L27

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

theorem GlobalTheory.LocalDivisor.ord_nonneg_of_isIntegral (P : HeightOneSpectrum (𝓞 E)) {y : E} (hy : IsIntegral ℤ y) :
    0 ≤ ord P y := by sorry
