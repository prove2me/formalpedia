-- Prove2me | Theorems.hex_6c.hex_4f.Thm_P2M_GlobalTheory_GtBasis_eq_tanComb__c6546af0b300
-- name    : P2M_GlobalTheory_GtBasis_eq_tanComb__c6546af0b300
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:18:00.721505+00:00
-- url     : https://prove2.me/theorems/6c4f4c7c-2860-5563-a7bc-f2e045960bce
-- title:
--   P2 M Global Theory Gt Basis eq tan Comb  c6546af0b300: P2 M Global Theory Gt Basis eq tan Comb  c6546af0b300
-- statement:
--   The P2 M Global Theory Gt Basis eq tan Comb  c6546af0b300 construction uses the P2 M Global Theory Gt Basis eq tan Comb  c6546af0b300 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieBasisTorusExtensionOfLiftsAndDuals.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieBasisTorusExtensionOfLiftsAndDuals.lean#L73-L78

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

theorem P2M_GlobalTheory_GtBasis_eq_tanComb__c6546af0b300 {m : ℕ} {c : Fin m → R} {v : Fin m → (epsR R ⟶ G)} {w : epsR R ⟶ G} (h : IsLieComb c v w) :
    w = tanComb c v := by sorry

alias «GlobalTheory».«GtBasis».«eq_tanComb'» := P2M_GlobalTheory_GtBasis_eq_tanComb__c6546af0b300
