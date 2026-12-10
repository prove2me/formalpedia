-- Prove2me | Theorems.hex_49.hex_13.Thm_GlobalTheory_ChernReg_iteratedDeriv_comp_eq_iterate_holSpray
-- name    : GlobalTheory.ChernReg.iteratedDeriv_comp_eq_iterate_holSpray
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:05:31.245439+00:00
-- url     : https://prove2.me/theorems/49130d5b-5818-51a7-abf6-b5610d689011
-- title:
--   Chern Reg: iterated Deriv comp eq iterate hol Spray
-- statement:
--   The Chern Reg construction uses the iterated Deriv comp eq iterate hol Spray property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L134-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L134-L146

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
variable {U : Set (V d)} {b : V d → Matrix (Fin d) (Fin d) ℂ} {z ξ : V d} {u : ℝ → V d}

theorem GlobalTheory.ChernReg.iteratedDeriv_comp_eq_iterate_holSpray (d : ℕ) (U : Set (V d)) (b : V d → Matrix (Fin d) (Fin d) ℂ)
    (g : V d → V d) (hU : IsOpen U)
    (hJ : ∀ n, ContDiffOn ℝ ∞ (GlobalTheory.ChernReg.jet b n) (U ×ˢ (Set.univ : Set (V d))))
    (hg : DifferentiableOn ℂ g U) : ∀ z ∈ U, ∀ (ξ : V d) (u : ℝ → V d), ContDiffAt ℝ ∞ u 0 →
      (∀ n, iteratedDeriv n u 0 = GlobalTheory.ChernReg.jet b n (z, ξ)) → ∀ (n : ℕ),
      iteratedDeriv n (g ∘ u) 0 = (GlobalTheory.ChernReg.holSpray b)^[n] (g ∘ Prod.fst) (z, ξ) := by sorry
