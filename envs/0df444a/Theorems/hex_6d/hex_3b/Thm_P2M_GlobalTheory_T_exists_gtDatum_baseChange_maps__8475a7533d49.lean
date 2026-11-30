-- Prove2me | Theorems.hex_6d.hex_3b.Thm_P2M_GlobalTheory_T_exists_gtDatum_baseChange_maps__8475a7533d49
-- name    : P2M_GlobalTheory_T_exists_gtDatum_baseChange_maps__8475a7533d49
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:14:30.726265+00:00
-- url     : https://prove2.me/theorems/6d3bd002-faf1-536b-851a-ef2278d1b52c
-- title:
--   P2 M Global Theory T exists gt Datum base Change maps  8475a7533d49: P2 M Global Theory T exists gt Datum base Change maps  8475a7533d49
-- statement:
--   The P2 M Global Theory T exists gt Datum base Change maps  8475a7533d49 construction uses the P2 M Global Theory T exists gt Datum base Change maps  8475a7533d49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGtDatumBaseChangeMapsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGtDatumBaseChangeMapsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_ba.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtDatumBaseChangeMaps
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_ee.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtDatumBaseChangeMapsStatement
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
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_gtDatum_baseChange_maps__8475a7533d49 : ∀ (S S' : Scheme.{0}) (f : S' ⟶ S) (E : SplitExt S) (G : Over S) [GrpObj G] (d : E.GtDatum G), ∃ (E' : SplitExt S') (xe : E'.X ≃+ E.X) (d' : E'.GtDatum ((Over.pullback f).obj G)) (π : E'.B.left ⟶ E.B.left), IsGrpPullback E'.B E.B f π ∧ d'.q.left ≫ π = pullback.fst G.hom f ≫ d.q.left ∧ (∀ χ, LBIso (E'.O χ).L ((E.O (xe χ)).L.pull π)) ∧ ∀ (Z : Over S') (τ : Z ⟶ splitTorus S' E'.X), ∃ τ₀ : Over.mk (Z.hom ≫ f) ⟶ splitTorus S E.X, (τ₀ ≫ d.i).left = (τ ≫ d'.i).left ≫ pullback.fst G.hom f ∧ ∀ (χ : E'.X) (z : Z.left), gm (Y := Z.left) τ₀.left z ⊤ (charUnit S E.X (xe χ)) = gm τ.left z ⊤ (charUnit S' E'.X χ) := by sorry

alias «GlobalTheory».«T».«exists_gtDatum_baseChange_maps'» := P2M_GlobalTheory_T_exists_gtDatum_baseChange_maps__8475a7533d49
