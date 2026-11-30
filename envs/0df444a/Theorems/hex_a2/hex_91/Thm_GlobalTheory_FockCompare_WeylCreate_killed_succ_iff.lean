-- Prove2me | Theorems.hex_a2.hex_91.Thm_GlobalTheory_FockCompare_WeylCreate_killed_succ_iff
-- name    : GlobalTheory.FockCompare.WeylCreate.killed_succ_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:23:39.697747+00:00
-- url     : https://prove2.me/theorems/a291d5d1-c744-5684-915a-ef53614c37f2
-- title:
--   Weyl Create: killed succ iff
-- statement:
--   The Weyl Create construction uses the killed succ iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsKilledByOperatorProductsSuccCreationApply.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsKilledByOperatorProductsSuccCreationApply.lean#L11-L20

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_d9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKilledByOperatorProductsSuccCreationApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FockCompare GlobalTheory.FockCompare.WeylCreate
open GlobalTheory.FockCompare
variable {I M : Type} [AddCommGroup M] [Module ℂ M] {a : I → Module.End ℂ M}

theorem GlobalTheory.FockCompare.WeylCreate.killed_succ_iff (N : ℕ) (m : M) : Killed a (N + 1) m ↔ ∀ i, Killed a N (a i m) := by sorry
