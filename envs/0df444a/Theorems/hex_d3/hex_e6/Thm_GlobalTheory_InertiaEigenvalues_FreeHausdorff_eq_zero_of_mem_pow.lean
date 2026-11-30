-- Prove2me | Theorems.hex_d3.hex_e6.Thm_GlobalTheory_InertiaEigenvalues_FreeHausdorff_eq_zero_of_mem_pow
-- name    : GlobalTheory.InertiaEigenvalues.FreeHausdorff.eq_zero_of_mem_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:28:35.459537+00:00
-- url     : https://prove2.me/theorems/d3e63666-c4ee-552d-99e8-c88785ed92ea
-- title:
--   Free Hausdorff: eq zero of mem pow
-- statement:
--   The Free Hausdorff construction uses the eq zero of mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsHausdorffInvariantsQuotientOfFiniteFree.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsHausdorffInvariantsQuotientOfFiniteFree.lean#L8-L25

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHausdorffInvariantsQuotientOfFiniteFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InertiaEigenvalues GlobalTheory.InertiaEigenvalues.FreeHausdorff
open PowerSeries GlobalTheory.BK

theorem GlobalTheory.InertiaEigenvalues.FreeHausdorff.eq_zero_of_mem_pow {O K : Type} [CommRing O] [NormedField K] [Algebra O K]
    [IsUnitBall O K] {l : ℕ} (hl : ‖(l : K)‖ < 1) {y : O}
    (hy : ∀ n : ℕ, y ∈ Ideal.span {(l : O)} ^ n) : y = 0 := by sorry
