-- Prove2me | Theorems.hex_8b.hex_06.Thm_GlobalTheory_ChernReg_hasDerivAt_comp_derivs
-- name    : GlobalTheory.ChernReg.hasDerivAt_comp_derivs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:10:12.162457+00:00
-- url     : https://prove2.me/theorems/8b06015a-d4b3-54b4-8454-659babd6db8c
-- title:
--   Chern Reg: has Deriv At comp derivs
-- statement:
--   The Chern Reg construction uses the has Deriv At comp derivs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L62-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L62-L71

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.ChernReg.hasDerivAt_comp_derivs {u : ℝ → V d} {m : ℕ} {G : (Fin (m + 1) → V d) → V d} {t : ℝ}
    (hd : ∀ i : Fin (m + 1), DifferentiableAt ℝ (iteratedDeriv i u) t)
    (hG : DifferentiableAt ℂ G (fun i : Fin (m + 1) => iteratedDeriv i u t)) :
    HasDerivAt (fun t => G (fun i : Fin (m + 1) => iteratedDeriv i u t))
      (fderiv ℂ G (fun i : Fin (m + 1) => iteratedDeriv i u t)
        (fun i : Fin (m + 1) => iteratedDeriv (i + 1) u t)) t := by sorry
