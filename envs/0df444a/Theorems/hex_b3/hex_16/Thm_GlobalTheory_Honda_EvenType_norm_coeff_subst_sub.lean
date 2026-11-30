-- Prove2me | Theorems.hex_b3.hex_16.Thm_GlobalTheory_Honda_EvenType_norm_coeff_subst_sub
-- name    : GlobalTheory.Honda.EvenType.norm_coeff_subst_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:26:24.279323+00:00
-- url     : https://prove2.me/theorems/b3160319-71c5-45eb-b8ea-581d7db10b9f
-- title:
--   Even Type: norm coeff subst sub
-- statement:
--   The Even Type construction uses the norm coeff subst sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsHondaTypeEvenFrobeniusPowers.lean#L78-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsHondaTypeEvenFrobeniusPowers.lean#L78-L100

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_56.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_InverseEndoIntegralHolds
import Definitions.hex_ac.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogAdditiveModPrimeStatement
import Definitions.hex_3e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogEigenModPrimeStatement
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametricStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHondaTypeEvenFrobeniusPowers
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
noncomputable section
open GlobalTheory GlobalTheory.Honda
open GlobalTheory.Honda.EvenType
open Formalism.L2.Th1.C
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type}

theorem GlobalTheory.Honda.EvenType.norm_coeff_subst_sub {r : ℝ} (hr : 0 ≤ r) {A B : MvPowerSeries ι K}
    (hA : MvPowerSeries.constantCoeff A = 0) (hB : MvPowerSeries.constantCoeff B = 0)
    (hAB : (2 : ℕ∞) ≤ (A - B).order) (hI : IntMv (Formalism.G.unitBall K) A) (h : K⟦X⟧) (d : ι →₀ ℕ)
    (hlow : ∀ m < d.degree, ‖coeff m h‖ ≤ r) :
    ‖MvPowerSeries.coeff d (h.subst A) - coeff d.degree h * MvPowerSeries.coeff d (B ^ d.degree)‖ ≤ r := by sorry
