-- Prove2me | Theorems.hex_97.hex_72.Thm_GlobalTheory_KeyZh_charZero_of_arithBase
-- name    : GlobalTheory.KeyZh.charZero_of_arithBase
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:39:44.597211+00:00
-- url     : https://prove2.me/theorems/97723baf-8a2d-5b5a-b2c9-c804533d60d9
-- title:
--   Key Zh: char Zero of arith Base
-- statement:
--   The Key Zh construction uses the char Zero of arith Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantBundlePowEightIsoDetHodgePowFour.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantBundlePowEightIsoDetHodgePowFour.lean#L26-L30

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_62.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaEvenDegenerationGlobalStatement
import Definitions.hex_c3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinateDividesOnNonzeroLocusSectionStatement
import Definitions.hex_c1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGluedThetaSectionNonzeroEveryFibreStatement
import Definitions.hex_c2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianExtensionAbelianLocusNonemptyStatement
import Definitions.hex_62.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantBundlePowEightIsoDetHodgePowFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.KeyZh

theorem GlobalTheory.KeyZh.charZero_of_arithBase : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ZH.ArithBase o Ω] (M : ZH.RatModel o Ω), CharZero Γ(M.Z, ⊤) := by sorry
