-- Prove2me | Theorems.hex_b8.hex_d6.Thm_GlobalTheory_PhiGam_Sat_linearIndependent_phi
-- name    : GlobalTheory.PhiGam.Sat.linearIndependent_phi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:07:14.431605+00:00
-- url     : https://prove2.me/theorems/b8d60424-0eea-4741-84ab-c89c698da593
-- title:
--   Sat: linear Independent phi
-- statement:
--   The Sat construction uses the linear Independent phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiGammaModuleSaturationTheorem.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiGammaModuleSaturationTheorem.lean#L16-L23

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_32.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatComap
import Definitions.hex_57.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndepSpan
import Definitions.hex_1b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsMore
import Definitions.hex_b9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaModuleSaturationTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Sat
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k V] {l n : ℕ} {R : RingPG k l}

theorem GlobalTheory.PhiGam.Sat.linearIndependent_phi (D : ModPG R n V) (i : ZMod n) {ι : Type} {v : ι → V}
    (hv : LinearIndependent k⸨X⸩ v) : LinearIndependent k⸨X⸩ fun j => D.φ i (v j) := by sorry
