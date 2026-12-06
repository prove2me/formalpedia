-- Prove2me | Theorems.hex_9b.hex_74.Thm_GlobalTheory_ValAbove_isIntegral_of_mul_pow_mem
-- name    : GlobalTheory.ValAbove.isIntegral_of_mul_pow_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:13:58.795151+00:00
-- url     : https://prove2.me/theorems/9b740482-c2c4-55a9-b7ea-3e05b11d0dbb
-- title:
--   Val Above: is Integral of mul pow mem
-- statement:
--   The Val Above construction uses the is Integral of mul pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralQuotientOfValuationSubringAboveDvr.lean#L50-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralQuotientOfValuationSubringAboveDvr.lean#L50-L67

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_fa.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralQuotientOfValuationSubringAboveDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.Published.AbVarRed IsLocalRing
open GlobalTheory GlobalTheory.ValAbove

theorem GlobalTheory.ValAbove.isIntegral_of_mul_pow_mem {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω] (n : ℕ) (x z : Ω)
    (hz : ∀ t ≤ n, z * x ^ t ∈
      Submodule.span R ((fun i : ℕ => x ^ i) '' Set.Iic n)) :
    IsIntegral R z := by sorry
