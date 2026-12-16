-- Prove2me | Theorems.hex_6d.hex_bc.Thm_GlobalTheory_MBLow_AbCl_isD_unique
-- name    : GlobalTheory.MBLow.AbCl.isD_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:19:21.849601+00:00
-- url     : https://prove2.me/theorems/6dbc60cc-51fd-5df8-968c-da08e045e665
-- title:
--   Ab Cl: is D unique
-- statement:
--   The Ab Cl construction uses the is D unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClassicalThetaDescriptionAbelianPart.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClassicalThetaDescriptionAbelianPart.lean#L30-L41

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_56.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalAbelianPartValuesOfNormalFormStatement
import Definitions.hex_d9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalThetaNormalFormKeyDatumStatement
import Definitions.hex_50.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleValueClassicalNormalFormStatement
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_3d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationThetaSectionNonvanishingFibresStatement
import Definitions.hex_e9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorOfDualPointAdditiveLieCombStatement
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeyDatumBaseChangeLieBasisChangeDetPowStatement
import Definitions.hex_9b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalThetaDescriptionAbelianPart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.AbCl

theorem GlobalTheory.MBLow.AbCl.isD_unique {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} [Algebra (FractionRing R) ℂ] {N : NumD ℂ}
    {ν : NumOf D ℂ N} {g : ℕ} {d : AB N.toNumB g} {b₀ b : TE R ℂ ⟶ D.P.A} {W₀ W₁ W₂ : Fin g → ℂ}
    (h₀ : ∀ W', IsD ν d W' b₀ ↔ W' = W₀) (h₁ : IsD ν d W₁ b) (h₂ : IsD ν d W₂ b) : W₁ = W₂ := by sorry
