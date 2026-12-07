-- Prove2me | Theorems.hex_74.hex_da.Thm_GlobalTheory_FlagZ_isArithVar_hasHh_unique
-- name    : GlobalTheory.FlagZ.isArithVar_hasHh_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:26:58.805759+00:00
-- url     : https://prove2.me/theorems/74da7f59-5e1d-5eac-a576-a71a0a5ba174
-- title:
--   Flag Z: is Arith Var has Hh unique
-- statement:
--   The Flag Z construction uses the is Arith Var has Hh unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArithVarHasHhUnique.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArithVarHasHhUnique.lean#L12-L18

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_56.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmeticStatement
import Definitions.hex_93.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCountsStatement
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagZ

theorem GlobalTheory.FlagZ.isArithVar_hasHh_unique : ∀ (ι : Type) [Fintype ι] (N : ℕ), GlobalTheory.IsArithVar (flStr ι N) (dimFl ι N) ∧
    (GlobalTheory.Published.ArExists → HasHh ι N) ∧
    ∀ (h : HasHh ι N) (Φ : Pol ι N →ₗ[ℝ] ℝ), IsHh ι N Φ → Φ = hh h := by sorry
