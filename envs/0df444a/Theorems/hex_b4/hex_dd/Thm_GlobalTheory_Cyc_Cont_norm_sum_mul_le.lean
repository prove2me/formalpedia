-- Prove2me | Theorems.hex_b4.hex_dd.Thm_GlobalTheory_Cyc_Cont_norm_sum_mul_le
-- name    : GlobalTheory.Cyc.Cont.norm_sum_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:01:48.537125+00:00
-- url     : https://prove2.me/theorems/b4dd8e7b-4bb7-5835-9772-0b6731997223
-- title:
--   Cont: norm sum mul le
-- statement:
--   The Cont construction uses the norm sum mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicFrobeniusSystemContinuationOpenDisc.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicFrobeniusSystemContinuationOpenDisc.lean#L30-L34

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Cont
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.Cyc.Cont.norm_sum_mul_le {ι : Type} (s : Finset ι) (f : ι → K) {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    (h : ∀ i ∈ s, ‖f i‖ * x ≤ c) : ‖∑ i ∈ s, f i‖ * x ≤ c := by sorry
