-- Prove2me | Theorems.hex_7e.hex_6d.Thm_P2M_PositivityTheory_Xgf_TwoTangentVectors_spec_id__5bb8923df884
-- name    : P2M_PositivityTheory_Xgf_TwoTangentVectors_spec_id__5bb8923df884
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:44:28.281129+00:00
-- url     : https://prove2.me/theorems/7e6dbb39-0960-5aa3-8419-b5a4ca05db85
-- title:
--   P2 M Positivity Theory Xgf Two Tangent Vectors spec id  5bb8923df884: P2 M Positivity Theory Xgf Two Tangent Vectors spec id  5bb8923df884
-- statement:
--   The P2 M Positivity Theory Xgf Two Tangent Vectors spec id  5bb8923df884 construction uses the P2 M Positivity Theory Xgf Two Tangent Vectors spec id  5bb8923df884 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/RetractionTwoProjectionOne.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/RetractionTwoProjectionOne.lean#L91-L92

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_c5.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExpRowsPf
import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.TwoTangentVectors
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (x : Sp ℂ ⟶ X)

theorem P2M_PositivityTheory_Xgf_TwoTangentVectors_spec_id__5bb8923df884 : Spec.map (CommRingCat.ofHom (RingHom.id (DualNumber ℂ))) = 𝟙 _ := by sorry

alias «PositivityTheory».«Xgf».«TwoTangentVectors».«spec_id'» := P2M_PositivityTheory_Xgf_TwoTangentVectors_spec_id__5bb8923df884
