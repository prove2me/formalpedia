-- Prove2me | Theorems.hex_50.hex_62.Thm_GlobalTheory_PhiGam_TwistShift_zpow_smul_mem
-- name    : GlobalTheory.PhiGam.TwistShift.zpow_smul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:19:17.801606+00:00
-- url     : https://prove2.me/theorems/5062581e-8ea2-42cf-bf69-868ac997e5b0
-- title:
--   Twist Shift: zpow smul mem
-- statement:
--   The Twist Shift construction uses the zpow smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZpowSmulMem.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZpowSmulMem.lean#L53-L56

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_18.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SubIdBijOfContracting
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.TwistShift
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [IsScalarTower k⟦X⟧ k⸨X⸩ V]

theorem GlobalTheory.PhiGam.TwistShift.zpow_smul_mem {N : Submodule k⟦X⟧ V} (a : ℤ) {s t : ℤ} (h : a + s = t) {x : V} (hx : x ∈ sh s N) :
    vv k ^ a • x ∈ sh t N := by sorry
