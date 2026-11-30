-- Prove2me | Theorems.hex_cc.hex_12.Thm_P2M_GlobalTheory_AmpleSpan_comp_topIso_inv___8ecdfd5082ac
-- name    : P2M_GlobalTheory_AmpleSpan_comp_topIso_inv___8ecdfd5082ac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:18:41.237903+00:00
-- url     : https://prove2.me/theorems/cc12f1ef-a42a-4ff4-9bf1-3a1755de9361
-- title:
--   P2 M Global Theory Ample Span comp top Iso inv   8ecdfd5082ac: P2 M Global Theory Ample Span comp top Iso inv   8ecdfd5082ac
-- statement:
--   The P2 M Global Theory Ample Span comp top Iso inv   8ecdfd5082ac construction uses the P2 M Global Theory Ample Span comp top Iso inv   8ecdfd5082ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L624-L624
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L624-L624

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {L : LB A.left} {N : ℕ}
omit [GrpObj A]

theorem P2M_GlobalTheory_AmpleSpan_comp_topIso_inv___8ecdfd5082ac (g : Y' ⟶ S) : (g ≫ S.topIso.inv) ≫ (⊤ : S.Opens).ι = g := by sorry

alias «GlobalTheory».«AmpleSpan».«comp_topIso_inv_ι» := P2M_GlobalTheory_AmpleSpan_comp_topIso_inv___8ecdfd5082ac
