-- Prove2me | Theorems.hex_81.hex_85.Thm_GlobalTheory_Cyc_Cont_exists_bd_uniform
-- name    : GlobalTheory.Cyc.Cont.exists_bd_uniform
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:23:56.329342+00:00
-- url     : https://prove2.me/theorems/8185f6fb-2e46-5e8f-9223-e5b8b458f6fd
-- title:
--   Cont: exists bd uniform
-- statement:
--   The Cont construction uses the exists bd uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicFrobeniusSystemContinuationOpenDisc.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicFrobeniusSystemContinuationOpenDisc.lean#L87-L91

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

theorem GlobalTheory.Cyc.Cont.exists_bd_uniform {ι : Type} [Finite ι] {r : ℝ} (f : ι → K⟦X⟧) (h : ∀ i, ∃ c, Bd r c (f i)) :
    ∃ c, 0 ≤ c ∧ ∀ i, Bd r c (f i) := by sorry
