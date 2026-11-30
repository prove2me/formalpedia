-- Prove2me | Theorems.hex_6a.hex_46.Thm_GlobalTheory_BK_AhatEq_pow_dvd_derivative
-- name    : GlobalTheory.BK.AhatEq.pow_dvd_derivative
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:57:56.343529+00:00
-- url     : https://prove2.me/theorems/6a465537-288d-49fe-b327-7cce20f290f8
-- title:
--   Ahat Eq: pow dvd derivative
-- statement:
--   The Ahat Eq construction uses the pow dvd derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffTaylor.lean#L181-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConstantCoeffTaylor.lean#L181-L185

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_15.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTaylor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.AhatEq
variable {K : Type} [Field K] (P : Polynomial K)
variable {P}

theorem GlobalTheory.BK.AhatEq.pow_dvd_derivative {R : Type} [CommRing R] {m : ℕ} {x : R⟦X⟧} (h : X ^ (m + 1) ∣ x) :
    X ^ m ∣ PowerSeries.derivative R x := by sorry
