-- Prove2me | Theorems.hex_73.hex_e9.Thm_GlobalTheory_SymLin_uv_eq_one
-- name    : GlobalTheory.SymLin.uv_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:38:44.15516+00:00
-- url     : https://prove2.me/theorems/73e97614-1c79-5eaa-bcd8-fdd2daeb8d2e
-- title:
--   Sym Lin: uv eq one
-- statement:
--   The Sym Lin construction uses the uv eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsSymmetricLinearisationSquareDiagonalBundle.lean#L259-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsSymmetricLinearisationSquareDiagonalBundle.lean#L259-L262

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_43.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricLinearisationSquareDiagonalBundle
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.SymLin
variable {X X' Y Y' Y'' : Scheme.{0}}
variable {M : LB X}
open FreeAbelianGroup

theorem GlobalTheory.SymLin.uv_eq_one (hM : M.IsLB) (N : LB X') {a : Γ(Y, ⊤)ˣ} (h : uv M Y a = 1) : uv N Y a = 1 := by sorry
