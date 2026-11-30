-- Prove2me | Theorems.hex_b2.hex_92.Thm_P2M_Formalism_MainNotions_G_GLWeightTheory_divPow_zero__1059b23e90ae
-- name    : P2M_Formalism_MainNotions_G_GLWeightTheory_divPow_zero__1059b23e90ae
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:03:03.995526+00:00
-- url     : https://prove2.me/theorems/b2928df9-76b0-57a3-a698-d57c6eea5362
-- title:
--   P2 M Formalism Main Notions G GLWeight Theory div Pow zero  1059b23e90ae: P2 M Formalism Main Notions G GLWeight Theory div Pow zero  1059b23e90ae
-- statement:
--   The P2 M Formalism Main Notions G GLWeight Theory div Pow zero  1059b23e90ae construction uses the P2 M Formalism Main Notions G GLWeight Theory div Pow zero  1059b23e90ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DescendingProdEqFactorialChoose.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DescendingProdEqFactorialChoose.lean#L73-L78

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

theorem P2M_Formalism_MainNotions_G_GLWeightTheory_divPow_zero__1059b23e90ae (LL : Letters ι) (S : Set ι) (a b : Fin n) : divPow R LL S a b 0 = LinearMap.id := by sorry

alias «Formalism».«MainNotions».«G».«GLWeightTheory».«divPow_zero'» := P2M_Formalism_MainNotions_G_GLWeightTheory_divPow_zero__1059b23e90ae
