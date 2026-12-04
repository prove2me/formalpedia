-- Prove2me | Theorems.hex_a4.hex_98.Thm_GlobalTheory_Cyc_Cont_Bd_pow
-- name    : GlobalTheory.Cyc.Cont.Bd.pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:58:53.917099+00:00
-- url     : https://prove2.me/theorems/a49810aa-b254-58e7-a96b-171e2eed0ad9
-- title:
--   Bd: pow
-- statement:
--   The Bd construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicFrobeniusSystemContinuationOpenDisc.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicFrobeniusSystemContinuationOpenDisc.lean#L67-L70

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

theorem GlobalTheory.Cyc.Cont.Bd.pow {r c : ℝ} (hr : 0 < r) {a : K⟦X⟧} (ha : Bd r c a) (n : ℕ) : Bd r (c ^ n) (a ^ n) := by sorry
