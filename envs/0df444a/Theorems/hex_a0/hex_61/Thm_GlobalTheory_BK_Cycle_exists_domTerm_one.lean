-- Prove2me | Theorems.hex_a0.hex_61.Thm_GlobalTheory_BK_Cycle_exists_domTerm_one
-- name    : GlobalTheory.BK.Cycle.exists_domTerm_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:35.670003+00:00
-- url     : https://prove2.me/theorems/a06113e7-c7f1-4e9d-a048-d56f45d55492
-- title:
--   Cycle: exists dom Term one
-- statement:
--   The Cycle construction uses the exists dom Term one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L152-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L152-L158

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]

theorem GlobalTheory.BK.Cycle.exists_domTerm_one {f : K⟦X⟧} (h : ∀ n, ‖coeff n f‖ ≤ 1) (h' : ∃ n, ‖coeff n f‖ = 1) :
    ∃ i, DomTerm 1 f i 1 := by sorry
