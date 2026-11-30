-- Prove2me | Theorems.hex_9f.hex_9c.Thm_GlobalTheory_MomentHolder_lintegral_density
-- name    : GlobalTheory.MomentHolder.lintegral_density
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:00:43.100915+00:00
-- url     : https://prove2.me/theorems/9f9c0860-5c9d-5c87-8239-fc22f33fe3c8
-- title:
--   Moment Holder: lintegral density
-- statement:
--   The Moment Holder construction uses the lintegral density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ProductMomentBoundDensityMassOne.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ProductMomentBoundDensityMassOne.lean#L11-L19

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_ad.hex_b6.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorSumCounterexample
import Definitions.hex_0a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProductMomentBoundDensityMassOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset
open scoped ENNReal
open GlobalTheory GlobalTheory.MomentHolder

theorem GlobalTheory.MomentHolder.lintegral_density {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (Ph : Ω → ℝ)
    (hPh : AEMeasurable Ph ν) (h0 : ∀ x, 0 ≤ Ph x) (f : Ω → ℝ) (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(ν.withDensity fun x => ENNReal.ofReal (Ph x))
      = ∫⁻ x, ENNReal.ofReal (f x * Ph x) ∂ν := by sorry
