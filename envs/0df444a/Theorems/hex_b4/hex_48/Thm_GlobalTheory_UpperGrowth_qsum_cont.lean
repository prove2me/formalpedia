-- Prove2me | Theorems.hex_b4.hex_48.Thm_GlobalTheory_UpperGrowth_qsum_cont
-- name    : GlobalTheory.UpperGrowth.qsum_cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:29:28.808206+00:00
-- url     : https://prove2.me/theorems/b4486337-fc87-57ae-a93a-8e4244010e45
-- title:
--   Upper Growth: qsum cont
-- statement:
--   The Upper Growth construction uses the qsum cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImaginaryPeriodLowerBoundLog.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImaginaryPeriodLowerBoundLog.lean#L145-L147

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImaginaryPeriodLowerBoundLog
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Hor
open scoped Topology
open GlobalTheory GlobalTheory.UpperGrowth
open Complex

theorem GlobalTheory.UpperGrowth.qsum_cont {d : ℕ} (A : Fin d → Fin d → ℂ) :
    Continuous (fun v : Fin d → ℝ => (∑ i, ∑ j, (v i : ℂ) * A i j * (v j : ℂ)).im) := by sorry
