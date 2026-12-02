-- Prove2me | Theorems.hex_83.hex_e1.Thm_GlobalTheory_Dict_ColVac_mul_mem_tens_of_moves
-- name    : GlobalTheory.Dict.ColVac.mul_mem_tens_of_moves
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:25:36.437101+00:00
-- url     : https://prove2.me/theorems/83e10e62-ef09-52ad-8a6b-88c58218672f
-- title:
--   Col Vac: mul mem tens of moves
-- statement:
--   The Col Vac construction uses the mul mem tens of moves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaVacuumUnitaryColumnChangeUnitFactor.lean#L46-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaVacuumUnitaryColumnChangeUnitFactor.lean#L46-L55

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaVacuumUnitaryColumnChangeUnitFactor
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ColVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}
omit [IsCMField E]

theorem GlobalTheory.Dict.ColVac.mul_mem_tens_of_moves {Λ Λ' : Lt E n} {K : Lt E r} {h : Matrix (Fin n) (Fin n) E}
    (m : Moves h Λ Λ') {y : Matrix (Fin n) (Fin r) E} (hy : y ∈ tens Λ K) : h * y ∈ tens Λ' K := by sorry
