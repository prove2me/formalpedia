-- Prove2me | Theorems.hex_5e.hex_ef.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_third_estimate_along_family
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.third_estimate_along_family
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:45:35.263605+00:00
-- url     : https://prove2.me/theorems/5eef4db7-5873-5d56-a306-5e82bd842c38
-- title:
--   G5: third estimate along family
-- statement:
--   The G5 construction uses the third estimate along family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/ThirdEstimateOfNumericFacts.lean#L443-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/ThirdEstimateOfNumericFacts.lean#L443-L455

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_13.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.third_estimate_along_family {eps : ℝ} (Fm : FamP eps) (K : Consts) (_hK : K.Nonneg) (C31 Ce Cm : ℝ) (C : ℝ)
    (hC : 0 ≤ C) (X : ∀ x (i : Fm.Ix x), Inst (Fm.D x i) (Fm.L x i)) (Y : ∀ x (i : Fm.Ix x), LatInst (Fm.D x i))
    (hA : AdmFam Fm K X Y C31 Ce Cm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, WeightedPrimeSumBound (Fm.D x i) (Fm.L x i) (X x i) K C := by sorry
