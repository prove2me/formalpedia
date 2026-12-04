-- Prove2me | Theorems.hex_64.hex_96.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Bad_bad_le
-- name    : GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.bad_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:04:59.006132+00:00
-- url     : https://prove2.me/theorems/6496db0c-cb66-5ee8-9171-4ef2c5588e05
-- title:
--   Bad: bad le
-- statement:
--   The Bad construction uses the bad le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L239-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityBoundFromBoxVolumeGrowth.lean#L239-L290

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_a8.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowth
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
variable {K W : Type} [CommRing K] [Fintype W] {n M : ℕ} {H : Type} [MeasurableSpace H]
  [MeasurableSpace (Fin n → Fin M → K)]

theorem GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.bad_le (κ : K ≃+* (W → ℂ)) (μ : Measure (Fin n → Fin M → K)) (ν : Measure H)
    (q : (Fin n → Fin M → K) → H) (C₀ : ℝ≥0∞)
    (hbox : ∀ r : Fin n → W → ℝ, (∀ a w, 0 < r a w) → DenLE μ ν q (boxK κ r)
      (C₀ * ∏ a, ∏ w, ENNReal.ofReal (r a w) ^ (2 * (M - n))))
    (hshear : ∀ (S : Set (Fin n → Fin M → K)) (C : ℝ≥0∞) (a : Fin n) (s : Fin n → K), s a = 0 →
      DenLE μ ν q S C → DenLE μ ν q (shearK a s '' S) C)
    {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) {L : ℕ} (hL : 0 < L) (hLε : 4 * n * R ≤ L * ε) :
    DenLE μ ν q (boxK κ (fun _ _ => R) \ goodK κ R ε)
      (((Fintype.card W * n * (2 * L + 1) ^ (2 * n) : ℕ) : ℝ≥0∞) *
        (C₀ * (ENNReal.ofReal (2 * ε) ^ (2 * (M - n)) *
          (ENNReal.ofReal R ^ (2 * (M - n))) ^ (n * Fintype.card W)))) := by sorry
