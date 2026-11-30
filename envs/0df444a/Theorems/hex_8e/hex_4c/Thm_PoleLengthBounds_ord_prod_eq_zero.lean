-- Prove2me | Theorems.hex_8e.hex_4c.Thm_PoleLengthBounds_ord_prod_eq_zero
-- name    : PoleLengthBounds.ord_prod_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:07:10.580799+00:00
-- url     : https://prove2.me/theorems/8e4cde11-850e-5ff5-943b-7c4892df7c74
-- title:
--   Pole Length Bounds: ord prod eq zero
-- statement:
--   The Pole Length Bounds construction uses the ord prod eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/EqZeroOfOrdTop.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/EqZeroOfOrdTop.lean#L14-L17

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_9f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_EqZeroOfOrdTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {A : Type*} [CommRing A] [Algebra O A] {ϖ : O}

theorem PoleLengthBounds.ord_prod_eq_zero (ζ : Pts O A) [IsDVRAt ζ] (h : IsUnif A ϖ) {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, ord ϖ ζ (f i) = 0) : ord ϖ ζ (∏ i ∈ s, f i) = 0 := by sorry
