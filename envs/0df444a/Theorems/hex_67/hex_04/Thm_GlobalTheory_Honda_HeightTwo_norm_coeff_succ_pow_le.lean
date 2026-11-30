-- Prove2me | Theorems.hex_67.hex_04.Thm_GlobalTheory_Honda_HeightTwo_norm_coeff_succ_pow_le
-- name    : GlobalTheory.Honda.HeightTwo.norm_coeff_succ_pow_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:26:11.318599+00:00
-- url     : https://prove2.me/theorems/6704d68f-aee5-4a88-943d-c0a107a37685
-- title:
--   Height Two: norm coeff succ pow le
-- statement:
--   The Height Two construction uses the norm coeff succ pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeightTwoHondaTypeFirstCoeffNormEqOne.lean#L77-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeightTwoHondaTypeFirstCoeffNormEqOne.lean#L77-L89

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightTwoHondaTypeFirstCoeffNormEqOne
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
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.HeightTwo
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.Honda.HeightTwo.norm_coeff_succ_pow_le (g : K⟦X⟧) (hg0 : constantCoeff g = 0) (r : ℝ) (m : ℕ) (hr : 0 ≤ r)
    (hg : ∀ j ≤ m, ‖coeff j g‖ ≤ r) (k : ℕ) :
    ‖coeff (m + 1) (g ^ (k + 2))‖ ≤ r ^ (k + 2) := by sorry
