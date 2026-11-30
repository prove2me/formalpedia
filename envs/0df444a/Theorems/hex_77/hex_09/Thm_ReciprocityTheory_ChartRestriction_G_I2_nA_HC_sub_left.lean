-- Prove2me | Theorems.hex_77.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_I2_nA_HC_sub_left
-- name    : ReciprocityTheory.ChartRestriction.G.I2.nA_HC_sub_left
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:19:47.834463+00:00
-- url     : https://prove2.me/theorems/7709596c-e7c8-4e87-ad75-453cc8c0ecf3
-- title:
--   I2: n A HC sub left
-- statement:
--   The I2 construction uses the n A HC sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/LemmaNA.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/LemmaNA.lean#L51-L52

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_7f.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaNA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
noncomputable section
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.I2.nA_HC_sub_left (u v w : Fin n → EuclideanSpace ℂ ι) : HC (u - v) w = HC u w - HC v w := by sorry
