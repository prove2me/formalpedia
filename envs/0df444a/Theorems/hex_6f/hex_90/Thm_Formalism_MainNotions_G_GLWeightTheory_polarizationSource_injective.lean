-- Prove2me | Theorems.hex_6f.hex_90.Thm_Formalism_MainNotions_G_GLWeightTheory_polarizationSource_injective
-- name    : Formalism.MainNotions.G.GLWeightTheory.polarizationSource_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:50:15.43842+00:00
-- url     : https://prove2.me/theorems/6f90cac3-5b22-4dc8-b837-55e2f2e934ab
-- title:
--   GLWeight Theory: polarization Source injective
-- statement:
--   The GLWeight Theory construction uses the polarization Source injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DescendingProdEqFactorialChoose.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DescendingProdEqFactorialChoose.lean#L21-L25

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

theorem Formalism.MainNotions.G.GLWeightTheory.polarizationSource_injective (LL : Letters ι) (a b : Fin n) : Function.Injective (polarizationSource LL a b) := by sorry
