-- Prove2me | Theorems.hex_4d.hex_7a.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_isHomSub_of_hom
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.E4.isHomSub_of_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:05:32.420523+00:00
-- url     : https://prove2.me/theorems/4d7a02b5-1efd-58ff-aea3-203f2e785b50
-- title:
--   E4: is Hom Sub of hom
-- statement:
--   The E4 construction uses the is Hom Sub of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/VanishingBelowDimensionRule.lean#L145-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/VanishingBelowDimensionRule.lean#L145-L153

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E4
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R)
variable [GradedAlgebra 𝒜]

theorem Formalism.MainNotions.V.Pf.V2.Calc.E4.isHomSub_of_hom {𝔮 : Ideal R} (h : 𝔮.IsHomogeneous 𝒜) : (GMod.self 𝒜).IsHomSub 𝔮 := by sorry
