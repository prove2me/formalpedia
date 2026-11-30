-- Prove2me | Theorems.hex_4b.hex_c7.Thm_GlobalTheory_BK_Cycle_exists_domTerm_of_mul
-- name    : GlobalTheory.BK.Cycle.exists_domTerm_of_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:46.995867+00:00
-- url     : https://prove2.me/theorems/4bc77720-85a8-5b2a-9989-c5b0403121fe
-- title:
--   Cycle: exists dom Term of mul
-- statement:
--   The Cycle construction uses the exists dom Term of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L160-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormConstantCoeffEqOneOfEisensteinFrobeniusCycle.lean#L160-L176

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

theorem GlobalTheory.BK.Cycle.exists_domTerm_of_mul {f g : K⟦X⟧} (hf : ∀ n, ‖coeff n f‖ ≤ 1)
    (hg : ∀ n, ‖coeff n g‖ ≤ 1) {j : ℕ} (h : DomTerm 1 (f * g) j 1) : ∃ i, DomTerm 1 f i 1 := by sorry
