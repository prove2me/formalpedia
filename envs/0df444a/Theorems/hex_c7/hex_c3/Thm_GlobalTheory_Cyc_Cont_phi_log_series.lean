-- Prove2me | Theorems.hex_c7.hex_c3.Thm_GlobalTheory_Cyc_Cont_phi_log_series
-- name    : GlobalTheory.Cyc.Cont.phi_log_series
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:10.567904+00:00
-- url     : https://prove2.me/theorems/c7c38fcd-d759-53e4-974d-1ab00e6a8711
-- title:
--   Cont: phi log series
-- statement:
--   The Cont construction uses the phi log series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicFrobeniusSystemContinuationOpenDisc.lean#L165-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicFrobeniusSystemContinuationOpenDisc.lean#L165-L185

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
variable (l : ℕ) [hl : Fact l.Prime]

theorem GlobalTheory.Cyc.Cont.phi_log_series (K : Type) [Field K] [CharZero K] [Algebra ℤ_[l] K] (t : K⟦X⟧)
    (h0 : constantCoeff t = 0) (h1 : (1 + X) * derivative K t = 1) : phi l K t = (l : K⟦X⟧) * t := by sorry
