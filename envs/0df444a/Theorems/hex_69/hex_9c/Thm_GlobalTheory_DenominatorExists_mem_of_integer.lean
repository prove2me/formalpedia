-- Prove2me | Theorems.hex_69.hex_9c.Thm_GlobalTheory_DenominatorExists_mem_of_integer
-- name    : GlobalTheory.DenominatorExists.mem_of_integer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:31:45.913833+00:00
-- url     : https://prove2.me/theorems/699ce58c-e381-4bca-840c-100318d45132
-- title:
--   Denominator Exists: mem of integer
-- statement:
--   The Denominator Exists construction uses the mem of integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemOfInteger.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemOfInteger.lean#L30-L36

import Mathlib
import Definitions.hex_a8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfInteger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DenominatorExists
open NumberField

theorem GlobalTheory.DenominatorExists.mem_of_integer {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    (A : ValuationSubring Ω) (s : 𝓞 L) : algebraMap L Ω (s : L) ∈ A := by sorry
