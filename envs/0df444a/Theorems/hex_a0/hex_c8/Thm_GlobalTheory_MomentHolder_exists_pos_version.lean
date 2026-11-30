-- Prove2me | Theorems.hex_a0.hex_c8.Thm_GlobalTheory_MomentHolder_exists_pos_version
-- name    : GlobalTheory.MomentHolder.exists_pos_version
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:00:41.901392+00:00
-- url     : https://prove2.me/theorems/a0c83365-cf1e-544e-934f-da21568ca0aa
-- title:
--   Moment Holder: exists pos version
-- statement:
--   The Moment Holder construction uses the exists pos version property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ProductMomentBoundDensityMassOne.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ProductMomentBoundDensityMassOne.lean#L21-L31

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

theorem GlobalTheory.MomentHolder.exists_pos_version {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (f : Ω → ℝ)
    (hf : AEMeasurable f ν) (hpos : ∀ᵐ x ∂ν, 0 < f x) :
    ∃ g : Ω → ℝ, Measurable g ∧ (∀ x, 0 < g x) ∧ f =ᵐ[ν] g := by sorry
