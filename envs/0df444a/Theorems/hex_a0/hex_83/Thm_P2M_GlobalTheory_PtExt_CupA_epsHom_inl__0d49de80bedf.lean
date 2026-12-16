-- Prove2me | Theorems.hex_a0.hex_83.Thm_P2M_GlobalTheory_PtExt_CupA_epsHom_inl__0d49de80bedf
-- name    : P2M_GlobalTheory_PtExt_CupA_epsHom_inl__0d49de80bedf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:39:22.83997+00:00
-- url     : https://prove2.me/theorems/a08355d0-64fe-5c5d-8f86-7500518756a5
-- title:
--   P2 M Global Theory Pt Ext Cup A eps Hom inl  0d49de80bedf: P2 M Global Theory Pt Ext Cup A eps Hom inl  0d49de80bedf
-- statement:
--   The P2 M Global Theory Pt Ext Cup A eps Hom inl  0d49de80bedf construction uses the P2 M Global Theory Pt Ext Cup A eps Hom inl  0d49de80bedf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointWithZeroSecondCoordLeftCompSnd.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointWithZeroSecondCoordLeftCompSnd.lean#L71-L75

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_7b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentVectorContractionTwoCochainProductStatement
import Definitions.hex_c9.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointWithZeroSecondCoordLeftCompSnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PtExt GlobalTheory.PtExt.CupA
variable {R : Type} [CommRing R] {A B : Over (Sp R)} [GrpObj A] [GrpObj B]

theorem P2M_GlobalTheory_PtExt_CupA_epsHom_inl__0d49de80bedf {D D' : Type} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] (φ : D →ₐ[R] D')
    (r : D) : epsHom φ (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (φ r) := by sorry

alias «GlobalTheory».«PtExt».«CupA».«epsHom_inl'» := P2M_GlobalTheory_PtExt_CupA_epsHom_inl__0d49de80bedf
