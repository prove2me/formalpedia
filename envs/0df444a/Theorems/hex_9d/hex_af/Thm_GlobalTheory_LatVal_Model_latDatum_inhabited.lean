-- Prove2me | Theorems.hex_9d.hex_af.Thm_GlobalTheory_LatVal_Model_latDatum_inhabited
-- name    : GlobalTheory.LatVal.Model.latDatum_inhabited
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:14:45.57158+00:00
-- url     : https://prove2.me/theorems/9daf9557-e263-5177-ab98-2033d2bb85e6
-- title:
--   Model: lat Datum inhabited
-- statement:
--   The Model construction uses the lat Datum inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorsTransportPrinc.lean#L192-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorsTransportPrinc.lean#L192-L230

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

theorem GlobalTheory.LatVal.Model.latDatum_inhabited : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (d : ℕ) (δ : K) (ι : K →+* ℂ),
    Module.finrank ℚ K = 2 ∧ 0 < d ∧ δ ^ 2 = -(d : K) ∧
    ∃ (t : (Af K)ˣ) (Λ₀ Λ₁ : PeriodPair) (Ω₀ Ω₁ : ℂ), Ω₀ ^ 12 = latDisc Λ₀ ∧ Ω₁ ≠ Ω₀ ∧
      TorsTransport ι (RingEquiv.refl ℂ) t Λ₀ Λ₁ Ω₀ Ω₁ ∧
      ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (_ : Algebra K E) (I : Type) (_ : Fintype I)
        (φ : I → E →+* ℂ) (𝔣 : Ideal (OF E)), ∀ s, 1 ≤ s → IsLatDatum ι φ s 𝔣 ∅ := by sorry
