-- Prove2me | Theorems.hex_db.hex_3a.Thm_GlobalTheory_PeriodFormPos_real_pos_of_discrete
-- name    : GlobalTheory.PeriodFormPos.real_pos_of_discrete
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:19:55.520952+00:00
-- url     : https://prove2.me/theorems/db3ad11f-82da-5af6-80ef-73b2629f9e39
-- title:
--   Period Form Pos: real pos of discrete
-- statement:
--   The Period Form Pos construction uses the real pos of discrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/RealPosOfDiscrete.lean#L77-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/RealPosOfDiscrete.lean#L77-L113

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d7.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrderStatement
import Definitions.hex_0a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocalStatement
import Definitions.hex_3c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealPosOfDiscrete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.PeriodFormPos

theorem GlobalTheory.PeriodFormPos.real_pos_of_discrete {X ι : Type} [AddCommGroup X] [Fintype ι] (b : Module.Basis ι ℤ X)
    (β : X → X → ℝ) (hs : ∀ a a', β a a' = β a' a)
    (hadd : ∀ a a' y, β (a + a') y = β a y + β a' y) (c : ℝ) (hc : 0 < c)
    (hint : ∀ a a', ∃ n : ℤ, β a a' = c * n) (hpos : ∀ a, a ≠ 0 → 0 < β a a)
    (x : ι → ℝ) (hx : x ≠ 0) : 0 < ∑ i, ∑ k, x i * x k * β (b i) (b k) := by sorry
