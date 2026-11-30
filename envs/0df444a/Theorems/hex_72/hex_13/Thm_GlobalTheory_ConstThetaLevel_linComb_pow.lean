-- Prove2me | Theorems.hex_72.hex_13.Thm_GlobalTheory_ConstThetaLevel_linComb_pow
-- name    : GlobalTheory.ConstThetaLevel.linComb_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:20:37.471312+00:00
-- url     : https://prove2.me/theorems/721322fc-324e-5da9-b469-e37914478c59
-- title:
--   Const Theta Level: lin Comb pow
-- statement:
--   The Const Theta Level construction uses the lin Comb pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ExistsLevelHasConstantThetaPt.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ExistsLevelHasConstantThetaPt.lean#L57-L62

import Mathlib
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_e8.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStdSympZmodStatement
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_39.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelHasConstantThetaPt
import Theorems.hex_d5.hex_bf.Thm_GlobalTheory_VVRank_linComb_pow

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ConstThetaLevel
open ThetaPtMove

theorem GlobalTheory.ConstThetaLevel.linComb_pow {S : Scheme.{0}} {A T : Over S} [GrpObj A] [IsCommMonObj A] {r M : ℕ} {y : Fin r → (T ⟶ A)}
    (h : ∀ i, y i ^ M = 1) (a : Fin r → ℕ) : linComb y a ^ M = 1 := by sorry
