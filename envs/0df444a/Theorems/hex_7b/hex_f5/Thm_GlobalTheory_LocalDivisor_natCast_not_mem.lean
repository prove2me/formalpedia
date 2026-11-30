-- Prove2me | Theorems.hex_7b.hex_f5.Thm_GlobalTheory_LocalDivisor_natCast_not_mem
-- name    : GlobalTheory.LocalDivisor.natCast_not_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:05:35.35392+00:00
-- url     : https://prove2.me/theorems/7bf57280-83af-4f13-b2e0-8da5db534bf9
-- title:
--   Local Divisor: nat Cast not mem
-- statement:
--   The Local Divisor construction uses the nat Cast not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdNonnegOfIsIntegral.lean#L40-L50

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

theorem GlobalTheory.LocalDivisor.natCast_not_mem (P : HeightOneSpectrum (𝓞 E)) {ℓ d : ℕ} (hℓ : ℓ.Prime)
    (hP : (ℓ : 𝓞 E) ∈ P.asIdeal) (hd : ¬ ℓ ∣ d) : (d : 𝓞 E) ∉ P.asIdeal := by sorry
