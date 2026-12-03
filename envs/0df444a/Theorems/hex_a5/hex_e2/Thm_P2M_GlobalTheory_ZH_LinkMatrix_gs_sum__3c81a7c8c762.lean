-- Prove2me | Theorems.hex_a5.hex_e2.Thm_P2M_GlobalTheory_ZH_LinkMatrix_gs_sum__3c81a7c8c762
-- name    : P2M_GlobalTheory_ZH_LinkMatrix_gs_sum__3c81a7c8c762
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:12:26.842244+00:00
-- url     : https://prove2.me/theorems/a5e2e7ce-8732-507f-9477-5458f87910cd
-- title:
--   P2 M Global Theory ZH Link Matrix gs sum  3c81a7c8c762: P2 M Global Theory ZH Link Matrix gs sum  3c81a7c8c762
-- statement:
--   The P2 M Global Theory ZH Link Matrix gs sum  3c81a7c8c762 construction uses the P2 M Global Theory ZH Link Matrix gs sum  3c81a7c8c762 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsInvertibleAdaptedBasisLinkMatrix.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsInvertibleAdaptedBasisLinkMatrix.lean#L24-L26

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_d8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleAdaptedBasisLinkMatrix
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LinkMatrix
open GlobalTheory.VVRank GlobalTheory.EmbPull GlobalTheory.FieldBaseChange

theorem P2M_GlobalTheory_ZH_LinkMatrix_gs_sum__3c81a7c8c762 {Y Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) (U : Y.Opens) (h : r z ∈ U) {J : Type} [Fintype J]
    (a : J → Γ(Y, U)) : gs r z U (∑ i, a i) = ∑ i, gs r z U (a i) := by sorry

alias «GlobalTheory».«ZH».«LinkMatrix».«gs_sum'» := P2M_GlobalTheory_ZH_LinkMatrix_gs_sum__3c81a7c8c762
