-- Prove2me | Theorems.hex_53.hex_4c.Thm_GlobalTheory_T_exists_groupScheme_baseChange_hom_of_grpPullback
-- name    : GlobalTheory.T.exists_groupScheme_baseChange_hom_of_grpPullback
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:22:40.342515+00:00
-- url     : https://prove2.me/theorems/534c3f29-5eb7-5938-8cd3-6a3431fa0560
-- title:
--   T: exists group Scheme base Change hom of grp Pullback
-- statement:
--   The T construction uses the exists group Scheme base Change hom of grp Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGroupSchemeBaseChangeHomOfGrpPullbackStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGroupSchemeBaseChangeHomOfGrpPullbackStatement.lean#L10-L11

import Mathlib
import Definitions.hex_5c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGroupSchemeBaseChangeHomOfGrpPullback
import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_e2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGroupSchemeBaseChangeHomOfGrpPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_groupScheme_baseChange_hom_of_grpPullback : ∀ (S S' : Scheme.{0}) (f : S' ⟶ S) (G A : Over S) [GrpObj G] [GrpObj A] (G' A' : Over S') [GrpObj G'] [GrpObj A'] (φG : G'.left ⟶ G.left) (φA : A'.left ⟶ A.left) (p : G ⟶ A), IsGrpPullback G' G f φG → IsGrpPullback A' A f φA → IsMonHom p → ∃ p' : G' ⟶ A', IsMonHom p' ∧ p'.left ≫ φA = φG ≫ p.left := by sorry
