-- Prove2me | Theorems.hex_aa.hex_89.Thm_GlobalTheory_ChernReg_holSpray_eventuallyEq
-- name    : GlobalTheory.ChernReg.holSpray_eventuallyEq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:05:15.29462+00:00
-- url     : https://prove2.me/theorems/aa898fe5-e43b-5dab-a8a5-8471905211dd
-- title:
--   Chern Reg: hol Spray eventually Eq
-- statement:
--   The Chern Reg construction uses the hol Spray eventually Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L35-L38

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ChernReg
variable {d : ℕ}

theorem GlobalTheory.ChernReg.holSpray_eventuallyEq {b : V d → Matrix (Fin d) (Fin d) ℂ} {f f' : V d × V d → V d}
    {q : V d × V d} (h : f =ᶠ[𝓝 q] f') : holSpray b f =ᶠ[𝓝 q] holSpray b f' := by sorry
