-- Prove2me | Theorems.hex_c2.hex_5e.Thm_GlobalTheory_IntComb_dotForm_apply
-- name    : GlobalTheory.IntComb.dotForm_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:21:52.038644+00:00
-- url     : https://prove2.me/theorems/c25e7f48-2d45-59b7-96d3-8783708b2870
-- title:
--   Int Comb: dot Form apply
-- statement:
--   The Int Comb construction uses the dot Form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicTemperedDistPoisson.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicTemperedDistPoisson.lean#L14-L14

import Mathlib
import Definitions.hex_f5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantDistributionCharacters
import Definitions.hex_01.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicTemperedDistPoisson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.IntComb

theorem GlobalTheory.IntComb.dotForm_apply (n : ℕ) (x y : Fin n → ℝ) : dotForm n x y = ∑ i, x i * y i := by sorry
