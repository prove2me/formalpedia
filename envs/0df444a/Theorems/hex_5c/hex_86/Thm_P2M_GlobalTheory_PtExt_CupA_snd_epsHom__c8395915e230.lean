-- Prove2me | Theorems.hex_5c.hex_86.Thm_P2M_GlobalTheory_PtExt_CupA_snd_epsHom__c8395915e230
-- name    : P2M_GlobalTheory_PtExt_CupA_snd_epsHom__c8395915e230
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:17:43.750503+00:00
-- url     : https://prove2.me/theorems/5c867a3c-bf57-50d9-add9-12896e9524bd
-- title:
--   P2 M Global Theory Pt Ext Cup A snd eps Hom  c8395915e230: P2 M Global Theory Pt Ext Cup A snd eps Hom  c8395915e230
-- statement:
--   The P2 M Global Theory Pt Ext Cup A snd eps Hom  c8395915e230 construction uses the P2 M Global Theory Pt Ext Cup A snd eps Hom  c8395915e230 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointWithZeroSecondCoordLeftCompSnd.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointWithZeroSecondCoordLeftCompSnd.lean#L67-L69

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_7b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentVectorContractionTwoCochainProductStatement
import Definitions.hex_c9.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointWithZeroSecondCoordLeftCompSnd
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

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

theorem P2M_GlobalTheory_PtExt_CupA_snd_epsHom__c8395915e230 {D D' : Type} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] (φ : D →ₐ[R] D')
    (z : DualNumber D) : (epsHom φ z).snd = φ z.snd := by sorry

alias «GlobalTheory».«PtExt».«CupA».«snd_epsHom'» := P2M_GlobalTheory_PtExt_CupA_snd_epsHom__c8395915e230
