-- Prove2me | Theorems.hex_ad.hex_e3.Thm_GlobalTheory_ValAbove_partialSum_mul_pow_mem
-- name    : GlobalTheory.ValAbove.partialSum_mul_pow_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:14:00.100842+00:00
-- url     : https://prove2.me/theorems/ade3dde8-ceff-5c2c-8df5-21be652370c4
-- title:
--   Val Above: partial Sum mul pow mem
-- statement:
--   The Val Above construction uses the partial Sum mul pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralQuotientOfValuationSubringAboveDvr.lean#L12-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralQuotientOfValuationSubringAboveDvr.lean#L12-L48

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

theorem GlobalTheory.ValAbove.partialSum_mul_pow_mem {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω] (c : ℕ → R) (n : ℕ)
    (x : Ω) (h : ∑ i ∈ Finset.range (n + 1), c i • x ^ i = 0) {m t : ℕ} (hm : m ≤ n) (ht : t ≤ n + 1) :
    (∑ i ∈ Finset.Ico m (n + 1), c i • x ^ (i - m)) * x ^ t ∈
      Submodule.span R ((fun i : ℕ => x ^ i) '' Set.Iic n) := by sorry
