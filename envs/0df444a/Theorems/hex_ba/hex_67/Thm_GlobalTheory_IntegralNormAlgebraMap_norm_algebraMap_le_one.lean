-- Prove2me | Theorems.hex_ba.hex_67.Thm_GlobalTheory_IntegralNormAlgebraMap_norm_algebraMap_le_one
-- name    : GlobalTheory.IntegralNormAlgebraMap.norm_algebraMap_le_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:40.038414+00:00
-- url     : https://prove2.me/theorems/ba677b7e-8991-5d05-a434-05eaa110d46e
-- title:
--   Integral Norm Algebra Map: norm algebra Map le one
-- statement:
--   The Integral Norm Algebra Map construction uses the norm algebra Map le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegralBis.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegralBis.lean#L5-L8

import Mathlib
import Definitions.hex_3f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralNormAlgebraMap

theorem GlobalTheory.IntegralNormAlgebraMap.norm_algebraMap_le_one {l : ℕ} [Fact (Nat.Prime l)] (a : ℤ_[l]) :
    ‖algebraMap ℤ_[l] (PadicAlgCl l) a‖ ≤ 1 := by sorry
