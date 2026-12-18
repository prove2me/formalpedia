-- Prove2me | Theorems.hex_a7.hex_35.Thm_GlobalTheory_AV_AbVar_exists_isCharpoly
-- name    : GlobalTheory.AV.AbVar.exists_isCharpoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:26:46.387155+00:00
-- url     : https://prove2.me/theorems/a735e01f-1753-5751-9628-8d1af4f093dc
-- title:
--   Ab Var: exists is Charpoly
-- statement:
--   The Ab Var construction uses the exists is Charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyEndCharpolySpec.lean#L31-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyEndCharpolySpec.lean#L31-L58

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_de.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDim
import Definitions.hex_d8.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonicRatCharPolyAbelianVarietyStatement
import Definitions.hex_8e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyDegreePolynomialMapEqCharpolyRatioStatement
import Definitions.hex_d4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCharpolyOfMonicIntegralAnnihilatorStatement
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFiniteFreeFinrankLeFourMulDimStatement
import Definitions.hex_82.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyEndCharpolySpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.exists_isCharpoly {K : Type} [Field K] (A : AbVar K) (f : End A) : ∃ P, IsCharpoly f P := by sorry
