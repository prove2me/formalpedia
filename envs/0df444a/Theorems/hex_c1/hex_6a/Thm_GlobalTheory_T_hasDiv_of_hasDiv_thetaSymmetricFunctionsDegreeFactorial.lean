-- Prove2me | Theorems.hex_c1.hex_6a.Thm_GlobalTheory_T_hasDiv_of_hasDiv_thetaSymmetricFunctionsDegreeFactorial
-- name    : GlobalTheory.T.hasDiv_of_hasDiv_thetaSymmetricFunctionsDegreeFactorial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:03:14.235675+00:00
-- url     : https://prove2.me/theorems/c16af168-d848-57c2-91ef-1c861d1a94ec
-- title:
--   T: has Div of has Div theta Symmetric Functions Degree Factorial
-- statement:
--   The T construction uses the has Div of has Div theta Symmetric Functions Degree Factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDivOfHasDivThetaSymmetricFunctionsDegreeFactoStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDivOfHasDivThetaSymmetricFunctionsDegreeFactoStatement.lean#L12-L13

import Mathlib
import Definitions.hex_9c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDivOfHasDivThetaSymmetricFunctionsDegreeFacto
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_98.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDivOfHasDivThetaSymmetricFunctionsDegreeFactoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasDiv_of_hasDiv_thetaSymmetricFunctionsDegreeFactorial : ∀ (k Ω : Type) [CommRing k] [Field Ω] [Algebra k Ω] (M : RatModel k Ω) (N : ℕ) (c : Fin N → Ω), Geo.Tor.IsNormalScheme M.Z → M.HasDiv (symTup c) → M.HasDiv c := by sorry
