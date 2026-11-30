-- Prove2me | Theorems.hex_94.hex_30.Thm_GlobalTheory_FixNormCls_ord_zero
-- name    : GlobalTheory.FixNormCls.ord_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:54:22.903636+00:00
-- url     : https://prove2.me/theorems/94302ea0-edaa-4499-9925-f28db7f322b5
-- title:
--   Fix Norm Cls: ord zero
-- statement:
--   The Fix Norm Cls construction uses the ord zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeMapPrimeMap.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeMapPrimeMap.lean#L36-L37

import Mathlib
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CountSpanSingletonRingEquiv
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.FixNormCls
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.FixNormCls.ord_zero (P : HeightOneSpectrum (𝓞 E)) : ord P (0 : E) = 0 := by sorry
