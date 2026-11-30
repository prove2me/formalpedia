-- Prove2me | Theorems.hex_61.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_neg_le_nval_of_mem
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.neg_le_nval_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:08:00.10629+00:00
-- url     : https://prove2.me/theorems/61ad7b09-8f6e-515c-ba7a-66dffc7341a4
-- title:
--   Pullback Sections: neg le nval of mem
-- statement:
--   The Pullback Sections construction uses the neg le nval of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/PlaceBoundSplitOfIntegral.lean#L63-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/PlaceBoundSplitOfIntegral.lean#L63-L79

import Definitions.hex_32.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIntegralUnramified
import Definitions.hex_68.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceBoundSplitOfIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {la : HeightOneSpectrum R} {V : Type} {K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field K'] [Algebra V K'] [IsFractionRing V K']

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.neg_le_nval_of_mem {ι : K →+* K'} {e : ℕ} (ho : OverLa la V ι e) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (p m : ℕ) (x : K') (hx : ι a ^ p * (ι b ^ m * x) ∈ (algebraMap V K').range) :
    (((-(((vLa la a : ℤ) : ℝ) * (p : ℝ) + ((vLa la b : ℤ) : ℝ) * (m : ℝ))) : ℝ) : EReal) ≤ nval V e x := by sorry
