-- Prove2me | Theorems.hex_cd.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_nval_pow_smul
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.nval_pow_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:07:57.540242+00:00
-- url     : https://prove2.me/theorems/cd2b967f-0fba-5dfb-b3d3-87762e9449cb
-- title:
--   Pullback Sections: nval pow smul
-- statement:
--   The Pullback Sections construction uses the nval pow smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/PlaceBoundSplitOfIntegral.lean#L37-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/PlaceBoundSplitOfIntegral.lean#L37-L61

import Definitions.hex_32.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIntegralUnramified
import Definitions.hex_68.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceBoundSplitOfIntegral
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

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.nval_pow_smul {ι : K →+* K'} {e : ℕ} (ho : OverLa la V ι e) {a : K} (ha : a ≠ 0) (n : ℕ) (x : K') :
    nval V e (ι a ^ n * x) = ((((n : ℤ) * vLa la a : ℤ) : ℝ) : EReal) + nval V e x := by sorry
