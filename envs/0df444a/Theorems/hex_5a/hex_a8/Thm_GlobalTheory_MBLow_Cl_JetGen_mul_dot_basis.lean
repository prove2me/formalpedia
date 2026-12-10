-- Prove2me | Theorems.hex_5a.hex_a8.Thm_GlobalTheory_MBLow_Cl_JetGen_mul_dot_basis
-- name    : GlobalTheory.MBLow.Cl.JetGen.mul_dot_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T08:56:45.211399+00:00
-- url     : https://prove2.me/theorems/5aa8571f-535d-5ae4-a1cd-244a650ad111
-- title:
--   Jet Gen: mul dot basis
-- statement:
--   The Jet Gen construction uses the mul dot basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionTangentGeneratorsHolomorphicFrame.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionTangentGeneratorsHolomorphicFrame.lean#L22-L29

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_54.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CmFieldHostElementAddConjEqOne
import Definitions.hex_42.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionCharacterValueConstantTermOneStatement
import Definitions.hex_7e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionDualCharValuesMulCubeStatement
import Definitions.hex_6c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeValueComplexPointsEqFrameAlternatingProductStatement
import Definitions.hex_f4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeValueEqFirstJetAlternatingProductStatement
import Definitions.hex_a6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionTangentGeneratorsHolomorphicFrame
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
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl GlobalTheory.MBLow.Cl.JetGen

theorem GlobalTheory.MBLow.Cl.JetGen.mul_dot_basis {X : Type} [AddCommGroup X] {r : ℕ} (bX : Module.Basis (Fin r) ℤ X) (f : X →+ ℂ) {c : ℂ}
    (hc : c ≠ 0) (χ : X) : c * (co bX χ ⬝ᵥ fun l => f (bX l) / c) = f χ := by sorry
