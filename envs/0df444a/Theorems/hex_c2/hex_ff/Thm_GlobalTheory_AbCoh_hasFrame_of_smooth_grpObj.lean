-- Prove2me | Theorems.hex_c2.hex_ff.Thm_GlobalTheory_AbCoh_hasFrame_of_smooth_grpObj
-- name    : GlobalTheory.AbCoh.hasFrame_of_smooth_grpObj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:33:42.965613+00:00
-- url     : https://prove2.me/theorems/c2ff7dcb-606e-5bee-a922-805fd227117d
-- title:
--   Ab Coh: has Frame of smooth grp Obj
-- statement:
--   The Ab Coh construction uses the has Frame of smooth grp Obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGlobalOneFormFrameOfSmoothGroupScheme.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGlobalOneFormFrameOfSmoothGroupScheme.lean#L14-L19

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_cb.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFrameOfIsBaseChange
import Definitions.hex_d7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalOneFormsIsBaseChangeTangentRepStatement
import Definitions.hex_ab.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentRepresentationSmoothGroupSchemeStatement
import Definitions.hex_22.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGlobalOneFormFrameOfSmoothGroupScheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbCoh

theorem GlobalTheory.AbCoh.hasFrame_of_smooth_grpObj : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A],
    Smooth A.hom → HasFrame (OAff A.hom) := by sorry
