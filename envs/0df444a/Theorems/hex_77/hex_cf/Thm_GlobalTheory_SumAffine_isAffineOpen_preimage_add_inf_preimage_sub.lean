-- Prove2me | Theorems.hex_77.hex_cf.Thm_GlobalTheory_SumAffine_isAffineOpen_preimage_add_inf_preimage_sub
-- name    : GlobalTheory.SumAffine.isAffineOpen_preimage_add_inf_preimage_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T09:24:57.294449+00:00
-- url     : https://prove2.me/theorems/77cf22db-3027-53c4-9922-8c2a1256ee00
-- title:
--   Sum Affine: is Affine Open preimage add inf preimage sub
-- statement:
--   The Sum Affine construction uses the is Affine Open preimage add inf preimage sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAffineOpenPreimageAddInfPreimageSubGrpScheme.lean#L41-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAffineOpenPreimageAddInfPreimageSubGrpScheme.lean#L41-L55

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_52.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageAddInfPreimageSubGrpScheme
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.EndOnTorsion
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SumAffine

theorem GlobalTheory.SumAffine.isAffineOpen_preimage_add_inf_preimage_sub (R : Type) [CommRing R] (A : Over (Sp R))
    [GrpObj A] [IsSeparated A.hom] (V : A.left.Opens) (hV : IsAffineOpen V) (T : Over (Sp R))
    [IsAffine T.left] (a : T ⟶ A) :
    IsAffineOpen ((fst A T * (snd A T ≫ a)).left ⁻¹ᵁ V ⊓
      (fst A T * (snd A T ≫ a)⁻¹).left ⁻¹ᵁ V) := by sorry
