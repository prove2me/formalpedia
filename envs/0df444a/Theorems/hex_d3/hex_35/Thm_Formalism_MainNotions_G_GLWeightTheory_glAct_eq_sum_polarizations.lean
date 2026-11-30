-- Prove2me | Theorems.hex_d3.hex_35.Thm_Formalism_MainNotions_G_GLWeightTheory_glAct_eq_sum_polarizations
-- name    : Formalism.MainNotions.G.GLWeightTheory.glAct_eq_sum_polarizations
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:39:49.888865+00:00
-- url     : https://prove2.me/theorems/d3353aa2-9bff-5f8a-94d5-eef7daf9706b
-- title:
--   GLWeight Theory: gl Act eq sum polarizations
-- statement:
--   The GLWeight Theory construction uses the gl Act eq sum polarizations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DescendingProdEqFactorialChoose.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DescendingProdEqFactorialChoose.lean#L40-L45

import Definitions.hex_23.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerSumSucc
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ}
open Classical

theorem Formalism.MainNotions.G.GLWeightTheory.glAct_eq_sum_polarizations (LL : Letters ι) (S : Set ι) (a b : Fin n) :
    glAct R LL S a b = ∑ l ∈ Finset.univ.filter (· ∈ S),
      polarizationDerivation (polarizationLetterSign R LL) (polarizationSource LL a b) (polarizationTarget LL a b) l := by sorry
