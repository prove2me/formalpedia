-- Prove2me | Theorems.hex_ab.hex_7c.Thm_GlobalTheory_GtBasis_isTangent_mul
-- name    : GlobalTheory.GtBasis.isTangent_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T06:15:59.082841+00:00
-- url     : https://prove2.me/theorems/ab7cdac0-913b-5591-8f2f-b20a2a8034c0
-- title:
--   Gt Basis: is Tangent mul
-- statement:
--   The Gt Basis construction uses the is Tangent mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieBasisTorusExtensionOfLiftsAndDuals.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieBasisTorusExtensionOfLiftsAndDuals.lean#L52-L54

import Mathlib
import Definitions.hex_df.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TanRel
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_f7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationPointsAddPullTangent
import Definitions.hex_b6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorLiftsToDegenerationPoint
import Definitions.hex_78.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationTangentPointUniqueLift
import Definitions.hex_53.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentRelationAdditiveScaling
import Definitions.hex_90.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsPointOfIffThick
import Definitions.hex_66.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionTangentCharacterValuesAdditiveStatement
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusTangentCombinationCharacterValuesStatement
import Definitions.hex_de.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBasisTorusExtensionOfLiftsAndDuals
import Theorems.hex_2d.hex_f2.Thm_GlobalTheory_HolLieFrame_isTangent_mul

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
noncomputable section
open GlobalTheory GlobalTheory.GtBasis
open GlobalTheory.TorusModel
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} [GrpObj G]

theorem GlobalTheory.GtBasis.isTangent_mul {y y' : epsR R ⟶ G} (h : IsTangent y) (h' : IsTangent y') : IsTangent (y * y') := by sorry
