-- Prove2me | Theorems.hex_90.hex_5a.Thm_GlobalTheory_LatVal_Model_exponents_add
-- name    : GlobalTheory.LatVal.Model.exponents_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:47:17.973595+00:00
-- url     : https://prove2.me/theorems/905ab975-a10e-56f3-97f9-c4429a0c4abe
-- title:
--   Model: exponents add
-- statement:
--   The Model construction uses the exponents add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorsTransportPrinc.lean#L131-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorsTransportPrinc.lean#L131-L138

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_e6.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_HasSumLocallyUniformlyWeierstrassZetaExcept
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsValuedHeckeCharRamified
import Definitions.hex_a8.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransportPrinc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (betaBound_vp c_vp cE_vp a0 n_vp)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt upIdele IsInvIdealOf IsLatOf)
open GlobalTheory.ToricTransport (coordIn)
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVal GlobalTheory.LatVal.Model
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LatVal.Model.exponents_add {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] (d s l : ℕ) (κ : I → ℕ) (𝔣 : Ideal (OF E))
    (z : ClassGroup (OF E) → ℚ) (hc : c_vp 𝔣 l ≠ 0) :
    betaBound_vp d s κ 𝔣 z l = 12 * (((cE_vp l z : ℝ) + ((2 * s * Fintype.card I : ℕ) : ℝ) * c_vp 𝔣 l +
          ((∑ i, κ i : ℕ) : ℝ) * (c_vp 𝔣 l + 1 + if l = 2 then 1 else 0)) +
      ((∑ i, κ i : ℕ) : ℝ) * (c_vp 𝔣 l + if l = d then 1 / 2 else 0) +
      ((2 * s * Fintype.card I + 2 * ∑ i, κ i : ℕ) : ℝ) * (a0 𝔣 l : ℝ)) := by sorry
