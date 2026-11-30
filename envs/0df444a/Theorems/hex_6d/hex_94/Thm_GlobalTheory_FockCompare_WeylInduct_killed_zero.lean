-- Prove2me | Theorems.hex_6d.hex_94.Thm_GlobalTheory_FockCompare_WeylInduct_killed_zero
-- name    : GlobalTheory.FockCompare.WeylInduct.killed_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:38:01.197498+00:00
-- url     : https://prove2.me/theorems/6d94a579-a77a-5f3d-872e-04bb71c38539
-- title:
--   Weyl Induct: killed zero
-- statement:
--   The Weyl Induct construction uses the killed zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemOfIsKilledByOperatorProductsVacuumCreation.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemOfIsKilledByOperatorProductsVacuumCreation.lean#L13-L18

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_22.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemOfIsKilledByOperatorProductsVacuumCreation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockCompare GlobalTheory.FockCompare.WeylInduct
open GlobalTheory.FockCompare
variable {I M : Type} [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.FockCompare.WeylInduct.killed_zero (a : I → Module.End ℂ M) (m : M) : Killed a 0 m ↔ m = 0 := by sorry
